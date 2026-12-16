"""Verify the N=17 one-common-neighbor certificate for nonedges."""
import json
import os
import subprocess
import sys
import tempfile
from multiprocessing import Pool
from fractions import Fraction as Q
from pathlib import Path
import geometry, marked, polynomial

def check(data):
    directory, which = data
    path = 'exact-25.json'
    if which == 0:
        d = json.loads(Path(path).read_text(), parse_float=Q)
        assert d['t']==Q(1,4) and d['theta']==Q(33,100) and d['common']==1
        assert d['sum']==Q(1422,1000) and type(d['mult']) is int and d['mult']>=0
        target = Path(directory) / 'ordinary.pol'
        polynomial.run(path, target)
        with open(target) as f:
            subprocess.run([directory+'/verify'], stdin=f, check=True)
        print('PASS ordinary',flush=True)
    else:
        marked.run(path, marked.Q(1,4), marked.Q(59,200), which-1,
                   exe=directory+'/marked')
        print('PASS marked, common flag',which-1,flush=True)

if __name__ == '__main__':
    if not __debug__: raise RuntimeError('Assertions required')
    os.chdir(Path(__file__).resolve().parent)
    workers = int(sys.argv[1]) if len(sys.argv)>1 else 1
    assert 1 <= workers <= 3
    geometry.check()
    with tempfile.TemporaryDirectory(dir='.') as directory:
        for name in ('verify','marked'):
            subprocess.run([os.environ.get('CXX','g++'),'-O3','-std=c++20',
                            name+'.cpp','-o',directory+'/'+name], check=True)
        with Pool(workers) as pool:
            pool.map(check, [(directory,i) for i in range(3)], chunksize=1)
    print('PASS N=17, cap 0.734, contacts at 0.33, every nonedge with'
          ' exactly one common neighbor has product below 0.25 under the face assumptions.')
