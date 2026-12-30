"""Reconstruct the 4,056-row input table from 24 archived Horizons responses."""
from csv import reader, writer
from io import StringIO
from decimal import Decimal
from pathlib import Path
import re

ROOT=Path(__file__).resolve().parents[1]
DB=ROOT/'inputs'

def build():
    rows=list(reader((DB/'bodies.csv').read_text(encoding='utf8').splitlines()))
    assert len(rows)==25 and len({r[0] for r in rows})==25
    stitched=[rows[0]+['t_s','x_km','y_km','z_km','vx_km_s','vy_km_s','vz_km_s']]
    for row in rows[1:]:
        sat,planet,name,source,mu=row
        raw=(DB/'horizons'/(sat+'.txt')).read_text(encoding='utf8')
        header,payload=raw.split('$$SOE')
        assert 'ICRF' in header and 'Geometric state vectors' in raw and '15 minutes' in header
        assert '(km/sec)' in raw and 'JDTDB' in header and Decimal(mu)>0
        assert re.search(r'Target body name:\s+.*\('+sat+r'\)\s+\{source:\s*'+re.escape(source)+r'\}',header)
        assert re.search(r'Center body name:\s+.*\('+sat[0]+r'99\)',header)
        data=list(reader(payload.split('$$EOE')[0].strip().splitlines()))
        assert len(data)==169
        for i,line in enumerate(data):
            f=[x.strip() for x in line]
            sec=-21600+i*900
            dt=(Decimal(f[0])-Decimal('2451545'))*86400
            assert abs(dt-sec)<Decimal('0.00005')
            assert len(f[2:8])==6 and all(Decimal(v).is_finite() for v in f[2:8])
            stitched.append(row+[str(sec)]+f[2:8])
    return stitched

def main():
    rows=build()
    buf=StringIO()
    writer(buf,lineterminator='\n').writerows(rows)
    table=buf.getvalue()
    assert table==(DB/'moons.csv').read_text(encoding='utf8')
    print(len(rows)-1,'geometric ICRF vectors from 24 moons agree exactly with inputs/moons.csv')
if __name__=='__main__':main()
