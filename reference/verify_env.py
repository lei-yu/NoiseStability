import platform, subprocess, numpy, sympy, sys
print('Python',sys.version.split()[0])
print('NumPy',numpy.__version__)
print('SymPy',sympy.__version__)
print('Machine',platform.machine())
print(subprocess.check_output(['g++','--version'],text=True).splitlines()[0])
