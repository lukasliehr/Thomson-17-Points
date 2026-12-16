"""Verify the N=17 zero-common-neighbor endpoint and band certificates."""
import json
import os
import subprocess
import sys
import tempfile
from multiprocessing import Pool
from fractions import Fraction as Q
from pathlib import Path
import marked
import polynomial

def file(i):
    return f'exact-{abs(i)}.json'

def check(data):
    directory, i, j = data
    if i == j:
        d = json.loads(Path(file(i)).read_text(), parse_float=Q)
        assert d['t'] == Q(i,100) and d['theta'] == Q(33,100) and d['common'] == 0
        assert d['charge'] == d['normal'] == 0
        path = Path(directory) / f'{i}.pol'
        polynomial.run(file(i), path)
        with open(path) as f:
            subprocess.run([directory+'/verify'], stdin=f, check=True)
        print('PASS ordinary',i,flush=True)
    else:
        marked.run(file(i)+','+file(j),marked.Q(i,100),marked.Q(j,100),0,
                   exe=directory+'/marked')
        print('PASS band',i,j,flush=True)

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    os.chdir(Path(__file__).resolve().parent)
    workers = int(sys.argv[1]) if len(sys.argv)>1 else 1
    assert 1 <= workers <= 4
    chains = [[-23,-22,-21,-20,-19,-18,-17,-14],[55,56]]
    with tempfile.TemporaryDirectory(dir='.') as directory:
        for name in ('verify','marked'):
            subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++20',
                            name+'.cpp','-o',directory+'/'+name], check=True)
        jobs = [(directory,i,i) for chain in chains for i in chain]
        jobs += [(directory,i,j) for chain in chains for i,j in zip(chain,chain[1:])]
        with Pool(workers) as pool:
            pool.map(check, jobs, chunksize=1)
    print('PASS N=17, cap 0.734, contacts at 0.33, no common neighbor excludes'
          ' [-0.23,-0.14] and [0.55,0.56].')
