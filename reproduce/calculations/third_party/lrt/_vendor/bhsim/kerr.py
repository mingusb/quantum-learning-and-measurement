"""Geodesics in the Kerr metric (Boyer-Lindquist coordinates, G = c = M = 1),
integrated on the GPU with PyTorch.

First-order Hamiltonian formulation with state y = (t, r, theta, phi, p_r,
p_theta) and the conserved momenta E = -p_t, Lz = p_phi as parameters of the
ODE system (so they cannot drift numerically). Setting a = 0 recovers
Schwarzschild exactly, so a single integrator serves both black holes.

Improvements over the reference repo (Black-Hole-Sim, CPU + scipy):
  * massive ray batches on the GPU (torch), RK4 with per-ray adaptive step
  * full Kerr metric (the reference repo is Schwarzschild-only)
  * correct backward ray tracing in Kerr: the incoming photon is integrated
    with h < 0 (with g_t_phi != 0 the path is NOT time-reversal symmetric
    because of frame dragging)
"""

import math
import torch


def horizon(a: float) -> float:
    return 1.0 + math.sqrt(max(1.0 - a * a, 0.0))


def r_isco(a: float) -> float:
    """Prograde ISCO radius (Bardeen-Press-Teukolsky)."""
    z1 = 1.0 + (1.0 - a * a) ** (1.0 / 3.0) * ((1.0 + a) ** (1.0 / 3.0) + (1.0 - a) ** (1.0 / 3.0))
    z2 = math.sqrt(3.0 * a * a + z1 * z1)
    return 3.0 + z2 - math.sqrt((3.0 - z1) * (3.0 + z1 + 2.0 * z2))


def inv_metric(a, r, th):
    """Contravariant components g^{tt}, g^{t phi}, g^{phi phi}, g^{rr}, g^{thth}."""
    a2 = a * a
    s = torch.sin(th)
    c = torch.cos(th)
    s2 = s * s + 1e-12
    Sig = r * r + a2 * c * c
    Del = r * r - 2.0 * r + a2
    R2 = r * r + a2
    A = R2 * R2 - a2 * Del * s2
    SD = Sig * Del
    gtt = -A / SD
    gtp = -2.0 * a * r / SD
    gpp = (Del - a2 * s2) / (SD * s2)
    grr = Del / Sig
    gthth = 1.0 / Sig
    return gtt, gtp, gpp, grr, gthth


def hamiltonian2(a, r, th, pr, pth, E, Lz):
    """2H = g^{mu nu} p_mu p_nu  (0 for null, -1 for timelike). Accuracy diagnostic."""
    gtt, gtp, gpp, grr, gthth = inv_metric(a, r, th)
    return (gtt * E * E - 2.0 * gtp * E * Lz + gpp * Lz * Lz
            + grr * pr * pr + gthth * pth * pth)


def eom(a, r, th, pr, pth, E, Lz):
    """Hamiltonian equations of motion. Analytic derivatives of g^{mu nu}
    (validated against autograd in scripts/validate.py)."""
    a2 = a * a
    s = torch.sin(th)
    c = torch.cos(th)
    s2 = s * s + 1e-12
    sin2t = 2.0 * s * c
    r2 = r * r
    Sig = r2 + a2 * c * c
    Del = r2 - 2.0 * r + a2
    Sig_r = 2.0 * r
    Sig_t = -a2 * sin2t
    Del_r = 2.0 * r - 2.0
    R2 = r2 + a2
    A = R2 * R2 - a2 * Del * s2
    A_r = 4.0 * r * R2 - a2 * s2 * Del_r
    A_t = -a2 * Del * sin2t

    SD = Sig * Del
    inv_SD = 1.0 / SD
    inv_SD2 = inv_SD * inv_SD
    SD_r = Sig_r * Del + Sig * Del_r
    SD_t = Sig_t * Del

    gtt = -A * inv_SD
    gtp = -2.0 * a * r * inv_SD
    grr = Del / Sig
    gthth = 1.0 / Sig
    Npp = Del - a2 * s2
    Dpp = SD * s2
    gpp = Npp / Dpp

    gtt_r = -(A_r * SD - A * SD_r) * inv_SD2
    gtt_t = -(A_t * SD - A * SD_t) * inv_SD2
    gtp_r = -2.0 * a * (SD - r * SD_r) * inv_SD2
    gtp_t = 2.0 * a * r * SD_t * inv_SD2
    inv_S2 = 1.0 / (Sig * Sig)
    grr_r = (Del_r * Sig - Del * Sig_r) * inv_S2
    grr_t = -Del * Sig_t * inv_S2
    gthth_r = -Sig_r * inv_S2
    gthth_t = -Sig_t * inv_S2
    Npp_r = Del_r
    Npp_t = -a2 * sin2t
    Dpp_r = SD_r * s2
    Dpp_t = SD_t * s2 + SD * sin2t
    inv_D2 = 1.0 / (Dpp * Dpp)
    gpp_r = (Npp_r * Dpp - Npp * Dpp_r) * inv_D2
    gpp_t = (Npp_t * Dpp - Npp * Dpp_t) * inv_D2

    E2 = E * E
    L2 = Lz * Lz
    EL = E * Lz
    pr2 = pr * pr
    pth2 = pth * pth

    dt = -gtt * E + gtp * Lz
    dph = gpp * Lz - gtp * E
    dr = grr * pr
    dth = gthth * pth
    dpr = -0.5 * (gtt_r * E2 - 2.0 * gtp_r * EL + gpp_r * L2 + grr_r * pr2 + gthth_r * pth2)
    dpth = -0.5 * (gtt_t * E2 - 2.0 * gtp_t * EL + gpp_t * L2 + grr_t * pr2 + gthth_t * pth2)
    return dt, dr, dth, dph, dpr, dpth


@torch.no_grad()
def trace(a, state, E, Lz, direction=1.0, h_fac=0.05, max_steps=5000,
          r_escape=70.0, disk=None, record_every=0, check_every=200,
          lz_snap=1e-4):
    """Integrate a batch of geodesics with per-ray adaptive-step RK4.

    state = (t, r, th, ph, pr, pth), 1-D tensors of equal size.
    direction = +1 forward in time, -1 backward ray tracing (rendering).
    disk = (r_in, r_out): opaque thin disk in the equatorial plane; the ray
    stops at the first crossing and (r, phi, t) are stored (interpolated).
    record_every > 0: store (r, th, ph) every k steps (for trajectory GIFs).
    Returns a dict with the final state, flags and disk-hit data.
    """
    t, r, th, ph, pr, pth = [x.clone() for x in state]
    N = r.shape[0]
    dev, dtype = r.device, r.dtype
    rh = horizon(a)
    r_cap = rh + 0.02

    # near-meridian rays: tiny Lz is snapped to exactly 0 (they then cross the
    # polar axis regularly, since every 1/sin^2 term carries a factor of Lz).
    # lz_snap ~ half a pixel worth of impact parameter in a render.
    Lz = torch.where(Lz.abs() < lz_snap * E.abs(), torch.zeros_like(Lz), Lz)
    lz_zero = Lz == 0.0
    s_min = torch.ones(N, dtype=dtype, device=dev)

    captured = torch.zeros(N, dtype=torch.bool, device=dev)
    ever_bad = torch.zeros(N, dtype=torch.bool, device=dev)
    escaped = torch.zeros(N, dtype=torch.bool, device=dev)
    disk_hit = torch.zeros(N, dtype=torch.bool, device=dev)
    hit_r = torch.zeros(N, dtype=dtype, device=dev)
    hit_ph = torch.zeros(N, dtype=dtype, device=dev)
    hit_t = torch.zeros(N, dtype=dtype, device=dev)
    active = torch.ones(N, dtype=torch.bool, device=dev)
    rec = []

    half_pi = math.pi / 2.0

    for i in range(max_steps):
        h = direction * h_fac * torch.clamp(torch.minimum(r - rh, 0.35 * r), 0.03, 25.0)
        # near the polar axis the Lz/sin^2 term demands shorter steps
        # (only affects rays with Lz != 0 that approach the axis)
        ax_shrink = torch.clamp(torch.sin(th).abs() / 0.12, 0.04, 1.0)
        h = h * torch.where(lz_zero, torch.ones_like(ax_shrink), ax_shrink)

        k1 = eom(a, r, th, pr, pth, E, Lz)
        h2 = 0.5 * h
        k2 = eom(a, r + h2 * k1[1], th + h2 * k1[2], pr + h2 * k1[4], pth + h2 * k1[5], E, Lz)
        k3 = eom(a, r + h2 * k2[1], th + h2 * k2[2], pr + h2 * k2[4], pth + h2 * k2[5], E, Lz)
        k4 = eom(a, r + h * k3[1], th + h * k3[2], pr + h * k3[4], pth + h * k3[5], E, Lz)
        h6 = h / 6.0
        t_n = t + h6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        r_n = r + h6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        th_n = th + h6 * (k1[2] + 2 * k2[2] + 2 * k3[2] + k4[2])
        ph_n = ph + h6 * (k1[3] + 2 * k2[3] + 2 * k3[3] + k4[3])
        pr_n = pr + h6 * (k1[4] + 2 * k2[4] + 2 * k3[4] + k4[4])
        pth_n = pth + h6 * (k1[5] + 2 * k2[5] + 2 * k3[5] + k4[5])

        bad = ~(torch.isfinite(r_n) & torch.isfinite(th_n)
                & torch.isfinite(pr_n) & torch.isfinite(pth_n))
        newly_cap = active & ((r_n < r_cap) | bad)
        newly_esc = active & (r_n > r_escape) & ~bad

        if disk is not None:
            r_in, r_out = disk
            # equatorial-plane crossing detected via the sign change of
            # cos(theta): robust under polar-axis crossings, where theta may
            # leave [0, pi] ((r, -theta, phi) == (r, theta, phi + pi))
            f_old = torch.cos(th)
            f_new = torch.cos(th_n)
            cross = active & ~bad & (f_old * f_new < 0.0)
            if cross.any():
                frac = f_old / (f_old - f_new + 1e-30)
                r_x = r + frac * (r_n - r)
                inside = cross & (r_x >= r_in) & (r_x <= r_out)
                hit_r = torch.where(inside, r_x, hit_r)
                hit_ph = torch.where(inside, ph + frac * (ph_n - ph), hit_ph)
                hit_t = torch.where(inside, t + frac * (t_n - t), hit_t)
                disk_hit = disk_hit | inside
                newly_cap = newly_cap & ~inside
                newly_esc = newly_esc & ~inside

        captured = captured | newly_cap
        ever_bad = ever_bad | (active & bad)
        escaped = escaped | newly_esc
        active = active & ~(newly_cap | newly_esc | disk_hit) & ~bad

        upd = active & ~bad
        t = torch.where(upd, t_n, t)
        r = torch.where(upd, r_n, r)
        th = torch.where(upd, th_n, th)
        ph = torch.where(upd, ph_n, ph)
        pr = torch.where(upd, pr_n, pr)
        pth = torch.where(upd, pth_n, pth)

        s_min = torch.where(upd, torch.minimum(s_min, torch.sin(th).abs()), s_min)

        if record_every and (i % record_every == 0):
            rec.append(torch.stack([r, th, ph]).clone())

        if (i + 1) % check_every == 0 and not active.any():
            break

    # rays that exhaust max_steps near the horizon count as captured
    captured = captured | active
    # rays with small-but-nonzero Lz that grazed the polar axis: numerically
    # unreliable in fp32 -> flag for inpainting
    ever_bad = ever_bad | ((s_min < 0.02) & (Lz.abs() > 0.0) & (Lz.abs() < 0.3))

    out = {"t": t, "r": r, "th": th, "ph": ph, "pr": pr, "pth": pth,
           "E": E, "Lz": Lz, "bad": ever_bad,
           "captured": captured, "escaped": escaped,
           "disk_hit": disk_hit, "hit_r": hit_r, "hit_ph": hit_ph, "hit_t": hit_t}
    if record_every:
        out["trail"] = torch.stack(rec)  # (n_rec, 3, N)
    return out


def escape_direction(a, res, direction=1.0):
    """Cartesian unit direction of the ray at escape (for sky mapping).

    With backward tracing (direction = -1) the traversed tangent points
    toward the origin of the light: exactly what the sky lookup needs.
    """
    r, th, ph = res["r"], res["th"], res["ph"]
    dt, dr, dth, dph, _, _ = eom(a, r, th, res["pr"], res["pth"],
                                 res.get("E"), res.get("Lz"))
    dr = direction * dr
    dth = direction * dth
    dph = direction * dph
    s, c = torch.sin(th), torch.cos(th)
    sp, cp = torch.sin(ph), torch.cos(ph)
    dx = dr * s * cp + r * dth * c * cp - r * s * sp * dph
    dy = dr * s * sp + r * dth * c * sp + r * s * cp * dph
    dz = dr * c - r * dth * s
    n = torch.sqrt(dx * dx + dy * dy + dz * dz) + 1e-30
    return dx / n, dy / n, dz / n


def camera_rays(a, r_cam, th_cam, W, H, fov_x_deg, device, dtype=torch.float32):
    """Rays of a pinhole camera at (r_cam, th_cam, phi = 0) aimed at the center.

    ZAMO (zero-angular-momentum) observer with the standard orthonormal
    tetrad. The INCOMING photon is built (spatial direction toward the
    camera, local energy = 1) and trace(..., direction=-1) retraces it into
    the past. Returns (state, E, Lz). Local energy at the camera = 1 means
    the disk g-factor is simply g = 1 / (u^t (E - Omega Lz)).
    """
    a2 = a * a
    s = math.sin(th_cam)
    c = math.cos(th_cam)
    s2 = s * s
    Sig = r_cam * r_cam + a2 * c * c
    Del = r_cam * r_cam - 2.0 * r_cam + a2
    R2 = r_cam * r_cam + a2
    A = R2 * R2 - a2 * Del * s2
    omega = 2.0 * a * r_cam / A

    half_x = math.tan(math.radians(fov_x_deg) / 2.0)
    half_y = half_x * H / W
    xs = torch.linspace(-half_x, half_x, W, device=device, dtype=dtype)
    ys = torch.linspace(half_y, -half_y, H, device=device, dtype=dtype)
    Y, X = torch.meshgrid(ys, xs, indexing="ij")
    X = X.reshape(-1)
    Y = Y.reshape(-1)

    # camera->scene direction in the tetrad: n = (-e_r, -Y e_th, X e_ph), normalized
    nr = -torch.ones_like(X)
    nth = -Y
    nph = X
    nn = torch.sqrt(nr * nr + nth * nth + nph * nph)
    nr, nth, nph = nr / nn, nth / nn, nph / nn
    # incoming photon: opposite spatial direction
    mr, mth, mph = -nr, -nth, -nph

    at = math.sqrt(A / (Sig * Del))
    p_t_up = at * torch.ones_like(X)
    p_ph_up = at * omega + mph * math.sqrt(Sig / A) / s
    p_r_up = mr * math.sqrt(Del / Sig)
    p_th_up = mth / math.sqrt(Sig)

    g_tt = -(1.0 - 2.0 * r_cam / Sig)
    g_tp = -2.0 * a * r_cam * s2 / Sig
    g_pp = (r_cam * r_cam + a2 + 2.0 * a2 * r_cam * s2 / Sig) * s2
    g_rr = Sig / Del
    g_thth = Sig

    E = -(g_tt * p_t_up + g_tp * p_ph_up)
    Lz = g_tp * p_t_up + g_pp * p_ph_up
    pr = g_rr * p_r_up
    pth = g_thth * p_th_up

    z = torch.zeros_like(X)
    state = (z.clone(), torch.full_like(X, r_cam), torch.full_like(X, th_cam),
             z.clone(), pr, pth)
    return state, E, Lz


def disk_g_factor(a, r, E, Lz):
    """g = nu_obs / nu_em for disk material on a circular equatorial orbit
    (relativistic Kepler, Omega = 1/(r^{3/2} + a)), with camera-local E = 1."""
    Om = 1.0 / (r ** 1.5 + a)
    g_tt = -(1.0 - 2.0 / r)
    g_tp = -2.0 * a / r
    g_pp = r * r + a * a + 2.0 * a * a / r
    ut = 1.0 / torch.sqrt(torch.clamp(-(g_tt + 2.0 * Om * g_tp + Om * Om * g_pp), 1e-8))
    return 1.0 / (ut * (E - Om * Lz))
