# How I checked the calculations

I start with 401 samples of the tidal field. I can check the measurement schedule and redraw the figures without downloading the ephemeris or solving the optimization problems again.

Run the following from the repository root with Python 3.11 or later.

```sh
python reproduce/calculations/run.py --verify
python -m pip install -r reproduce/calculations/requirements.txt
python reproduce/calculations/run.py
```

The first command checks the files against the recorded hashes. The last command writes the calculations and a report for each program in a new temporary directory. To choose the directory, add `--output` followed by a new directory name.

## What does a run check?

I compare the two-call and three-call experiments, the stopping and register schedules, the spectral estimates and all five figure files. I check the timing and noise bounds with the supplied witnesses. The intervals in `profile_intervals.csv` and the settings in `single_controls.csv` enter as inputs. The separate Lean proofs use exact integer tables. The code checks 4,056 position and velocity vectors for 24 moons against the input table.

The program uses the archived trajectories in the capture figure unless you request the Kerr calculation. It uses the stored waveform unless you request the ephemeris check. A match verifies a calculation under the model. The tide at the receiver and the collision conditions are physical inputs.

## Reconstruct the waveform

Download [de440s.bsp](https://ssd.jpl.nasa.gov/ftp/eph/planets/bsp/de440s.bsp) from JPL and place it in `reproduce/calculations` or set `DE440S` to its full path. The program checks the SHA-256 digest before it opens the file.

```sh
python reproduce/calculations/run.py --source
```

I use the geometric vectors from [JPL Horizons](https://ssd.jpl.nasa.gov/horizons/) in the ICRF, relative to each planet’s centre. The 15-minute samples start at 06:00 TDB on 1 January 2000 and run through 00:00 TDB on 3 January. They include the time needed for the propagation and interpolation calculations. See `inputs/bodies.csv` for the adopted gravitational parameters and JPL identifiers.

NASA/JPL Solar System Dynamics. Horizons System, data retrieved 27 December 2026. The data retain their source attribution. The paper cites the planetary ephemeris separately.

## Integrate the Kerr trajectories

With PyTorch installed in the same environment, add `--kerr`. I used Python 3.14.5 for the main programs and Python 3.12.16 with PyTorch 2.14.1 for the geodesics. I ran the geodesic calculation on the CPU in double precision.

```sh
python -m pip install -r reproduce/calculations/requirements-kerr.txt
python reproduce/calculations/run.py --source --kerr
```

For a separate environment, use `--kerr-python` followed by the path to its interpreter in place of `--kerr`. Install the Kerr requirements in that environment. See [the provenance note](third_party/PROVENANCE.md) for the pinned geometry code, its upstream sources and their licenses.

## Compare the files

A full run regenerates 24 reference files. A default run regenerates 21. The program compares their bytes, allowing a change of line endings in text tables and a change in the PyTorch build suffix if every result in the trajectory report agrees. It reports the suffixes separately. The numerical assertions run even when the output files later differ. The program exits with status 2 on a remaining file difference. Inspect the reports before attributing a difference to rounding.

I include the searches in `green-data/profiles.py` and `green-data/guarded_design.py` separately. They generate candidate settings. The checks use the supplied settings so that a solver choosing another optimum does not change the experiment.
