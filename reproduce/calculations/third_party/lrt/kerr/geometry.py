"""Timelike and null geodesics in ingoing Cartesian Kerr-Schild coordinates.

Signature -+++, G=c=M=1. State = (T, x, y, z, p_x, p_y, p_z). Positions
and velocities are contravariant. The stored momenta are covariant. E=-p_T.
T is Kerr-Schild time. The independent variable is the proper time of a
massive probe, or an affine parameter for a photon. There is no 1/Delta in
the integrator, including when r equals the outer horizon.
"""

import math

import torch

from .._vendor.bhsim import kerr as bl


def dot(x, y):
    return (x * y).sum(-1)


def vector(*xi):
    return torch.stack(torch.broadcast_tensors(*xi), dim=-1)


def scale(s, v):
    return s[..., None] * v


def radius(q, a):
    """Oblate Kerr r, distinct from Euclidean coordinate distance."""
    d = dot(q, q) - a * a
    return (0.5 * (d + (d.square() + 4 * (a * q[..., 2]).square()).sqrt())).sqrt()


def metric(q, a):
    """g = eta + 2 h k k, where the covector k=(1,ell) is null."""
    x, y, z = q.unbind(-1)
    r = radius(q, a)
    d = r * r + a * a
    ell = vector((r * x + a * y) / d, (r * y - a * x) / d, z / r)
    sigma = r * r + (a * ell[..., 2]).square()
    return r, r / sigma, ell


def energy(q, p, a, mass=1.0):
    """Future-directed root of 2H=-mass**2, including in the ergosphere."""
    _, h, ell = metric(q, a)
    c = 2 * h
    b = dot(ell, p)
    return (((1 + c) * (mass * mass + dot(p, p)) - c * b.square()).sqrt() - c * b) / (1 + c)


def hamiltonian2(q, p, E, a):
    _, h, ell = metric(q, a)
    return dot(p, p) - E.square() - 2 * h * (E + dot(ell, p)).square()


def rhs(state, E, a):
    """Hamilton's equations from 2H = p^2 - E^2 - 2h(E+ell.p)^2."""
    q, p = state[..., 1:4], state[..., 4:]
    x, y, z = q.unbind(-1)
    u, v, w = p.unbind(-1)
    r, h, ell = metric(q, a)
    d = r * r + a * a
    sigma = r / h
    dr = vector(h * x, h * y, d * z / (r * sigma))
    dh = scale(h * (3 / r - 4 * r / sigma), dr)
    dh = dh - vector(0 * r, 0 * r, 2 * a * a * h * z / (r * r * sigma))
    b = dot(ell, p)
    b_r = (x * u + y * v - 2 * r * (b - w * z / r)) / d - w * z / r.square()
    db = vector((r * u - a * v) / d, (a * u + r * v) / d, w / r) + scale(b_r, dr)
    k = E + b
    f = 2 * h * k
    return torch.cat(((E + f)[..., None], p - scale(f, ell),
                      scale(k.square(), dh) + scale(f, db)), dim=-1)


def advance(state, E, a, step):
    dt = step[..., None] if isinstance(step, torch.Tensor) and step.ndim else step
    k1 = rhs(state, E, a)
    k2 = rhs(state + 0.5 * dt * k1, E, a)
    k3 = rhs(state + 0.5 * dt * k2, E, a)
    k4 = rhs(state + dt * k3, E, a)
    return state + (dt / 6) * (k1 + 2 * k2 + 2 * k3 + k4)


def from_bl(a, r, th, ph, pr, pth, Lz, E=None):
    """Set initial data outside r+ using the vendored PyTorch Kerr metric.

    ph is the initial ingoing azimuth. Its integration constant and the
    origin of T are free. The cotangent transform includes BOTH coordinate
    shifts dT = dt + 2r/Delta dr and dPhi = dphi + a/Delta dr.
    Supply E when converting a photon instead of a massive probe.
    """
    if E is None:
        gtt, gtp, gpp, grr, gthth = bl.inv_metric(a, r, th)
        b = gtp * Lz
        c = 1 + gpp * Lz.square() + grr * pr.square() + gthth * pth.square()
        E = (b - (b.square() - gtt * c).sqrt()) / gtt
    si, co = th.sin(), th.cos()
    d = r.square() + a * a
    delta = d - 2 * r
    sig = r.square() + (a * co).square()
    # Cylindrical coordinate azimuth differs from ingoing Kerr azimuth.
    ang = ph + torch.atan(a / r)
    cp, sp = ang.cos(), ang.sin()
    R = d.sqrt() * si
    q = vector(R * cp, R * sp, r * co)
    pdr = pr + (2 * r * E - a * Lz) / delta + a * Lz / d
    pR = d.sqrt() * (r * si * pdr + co * pth) / sig
    pz = (d * co * pdr - r * si * pth) / sig
    p = vector(pR * cp - sp * Lz / R, pR * sp + cp * Lz / R, pz)
    return torch.cat((torch.zeros_like(r)[..., None], q, p), -1), E


def circular_L(r, a):
    """Prograde equatorial circular geodesic, outside its photon orbit."""
    s = r.sqrt()
    return (r.square() - 2 * a * s + a * a) / (r.pow(0.75) * (s * (r - 3) + 2 * a).sqrt())


def sky_basis(q):
    """Euclidean directions for expressing 3 covariant momentum components."""
    radial = q / torch.linalg.vector_norm(q, dim=-1, keepdim=True)
    x, y, z = radial.unbind(-1)
    east = vector(-y, x, torch.zeros_like(z)) / (x.square() + y.square()).sqrt()[..., None]
    north = torch.linalg.cross(radial, east)
    return radial, north, east


def to_pose(state, a):
    """Network targets in an unambiguous, nonsingular chart for these flights.

    The angle is Cartesian azimuth, not Boyer-Lindquist phi. North is positive
    latitude. The last three components are momenta, not local 3-velocities.
    """
    q, p = state[..., 1:4], state[..., 4:]
    r = radius(q, a)
    lat = (q[..., 2] / r).clamp(-1, 1).asin()
    az = torch.atan2(q[..., 1], q[..., 0])
    return vector(r, lat, az, *(dot(p, e) for e in sky_basis(q)))


def from_pose(pose, a, time):
    r, lat, az, pr, pn, pe = pose.unbind(-1)
    R = (r.square() + a * a).sqrt() * lat.cos()
    q = vector(R * az.cos(), R * az.sin(), r * lat.sin())
    er, en, ee = sky_basis(q)
    p = scale(pr, er) + scale(pn, en) + scale(pe, ee)
    return torch.cat((time[..., None], q, p), -1)


def inner(x, y, h, ell):
    """Spacetime inner product of contravariant four-vectors at one event."""
    kx = x[..., 0] + dot(ell, x[..., 1:])
    ky = y[..., 0] + dot(ell, y[..., 1:])
    return dot(x[..., 1:], y[..., 1:]) - x[..., 0] * y[..., 0] + 2 * h * kx * ky


def tetrad(state, a):
    """An orthonormal camera at rest with the probe, aimed inward, north up.

    This is a gimbal prescription. The frame is realigned each exposure,
    not parallel transported along the worldline. Reconstruct the timelike
    energy from the predicted spatial momentum to give every camera a
    physical local rest frame.
    """
    q, p = state[..., 1:4], state[..., 4:]
    _, h, ell = metric(q, a)
    u = rhs(state, energy(q, p, a), a)[..., :4]
    er, en, ee = sky_basis(q)
    axes = []
    for e in (-er, en, ee):
        v = torch.cat((torch.zeros_like(e[..., :1]), e), -1)
        v = v + scale(inner(v, u, h, ell), u)
        for prev in axes:
            v = v - scale(inner(v, prev, h, ell), prev)
        axes.append(v / inner(v, v, h, ell).sqrt()[..., None])
    return u, *axes


def camera(state, a, roll, yaw, width, height, fov=71.0, pitch=None, *, coordinates=None):
    """Per-pixel covariant photon momenta at a batch of comoving cameras.

    Returns [batch, height, width, 4] = (E, p_x, p_y, p_z), photon energy
    one in the observer rest frame. Trace these future vectors backward.
    """
    u, forward, north, east = tetrad(state, a)
    look = scale(yaw.cos(), forward) + scale(yaw.sin(), east)
    right = scale(yaw.cos(), east) - scale(yaw.sin(), forward)
    if pitch is not None:
        look, north = (scale(pitch.cos(), look) + scale(pitch.sin(), north),
                       scale(pitch.cos(), north) - scale(pitch.sin(), look))
    up = scale(roll.cos(), north) + scale(roll.sin(), right)
    side = scale(roll.cos(), right) - scale(roll.sin(), north)
    px = (2 * math.tan(math.radians(fov) / 2)) / width
    if coordinates is None:
        xs = (torch.arange(width, device=state.device, dtype=state.dtype) + 0.5 - width / 2) * px
        ys = (height / 2 - 0.5 - torch.arange(height, device=state.device, dtype=state.dtype)) * px
        ny, nx = torch.meshgrid(ys, xs, indexing="ij")
    else:
        # Coordinates are centers in the full focal plane, in pixel units.
        # This also handles disjoint supersampled tiles without a new lens.
        xs,ys=coordinates
        if xs.ndim!=2 or xs.shape!=ys.shape:
            raise ValueError("Expected two aligned sample grids")
        nx=(xs.to(state)-width/2)*px
        ny=(height/2-ys.to(state))*px
    d = look[:, None, None] + scale(nx, side[:, None, None]) + scale(ny, up[:, None, None])
    k = u[:, None, None] - d * (1 + nx.square() + ny.square()).rsqrt()[..., None]
    _, h, ell = metric(state[..., 1:4], a)
    ell = ell[:, None, None]
    c = 2 * h[:, None, None] * (k[..., 0] + dot(ell, k[..., 1:]))
    return torch.cat(((k[..., 0] - c)[..., None], k[..., 1:] + scale(c, ell)), -1)
