Principal level three, and the kernel of the cubic dyadic determinant inside it

Start in an empty scratch directory. Set v to the absolute path of this
verification directory. The commands use GAP, Magma, C++17, and Python 3.
The exact integer ranks use Magma. Each process uses one core.

For a fast independent replay, copy the .cpp files, ranks.m, matrices.txt,
identify.m, su.m and the two witness-?.txt files here. Uncompress the three
supplied .txt.gz files into scratch. Use sha256sum -c input-sha256.txt
(or shasum -a 256 -c input-sha256.txt) with the supplied checksum list.
  c++ -O3 -std=c++17 equations.cpp -o equations
  c++ -O3 -std=c++17 check-two.cpp -o check-two
  for j in 0 1 2 3 4; do
    ./equations "$j" 1350 "rows-$j.txt" 0
    magma -b job:="$j" ranks.m
  done
  for j in 0 1 2 3 4 5 6; do
    id=$((j+5))
    ./equations "$j" 1350 "rows-$id.txt" 1
    magma -b job:="$id" ranks.m
  done
  ./check-two 0
  ./check-two 1
  magma -b su.m
  magma -b job:=1 identify.m
  magma -b job:=4 identify.m

The first five rows of characters are 0, B1, B2+, B2-, B3 without a
dyadic twist. The next seven use delta with 0, B1, B2+, B2-, B3, -B1,
-B3. Dividing by a coboundary is valid for characteristic other than three.
The reported reductions modulo three of the matrices with characters do
not compute the cohomology of the principal subgroup in that characteristic.
ranks.txt gives the rank bounds and determinant gcds away from 2 and 3.
The two nonzero binary characters are represented by actual vectors over
F4 in witness-0.txt and witness-1.txt, with 2 denoting a primitive cube root.
check-two checks all the original relations on all cosets and verifies each
generator-to-subgroup identification in both directions on these vectors.
The short independent proof uses the surjective restriction of a Weil
cocycle in identify.m. Its numerical witness is in weil-witness.txt.

To regenerate the three compressed inputs from the lattice presentation,
copy the files named below to a fresh scratch directory.
  cp "$v"/{parent.g,matrices.txt,chain.m,covers.py,portable.py,mixed-input.py} .
  cp "$v"/../{nested.g,geometry.g,coarse-3.g} .
  gap -q -A -r -T --nointeract parent.g
  magma -b chain.m
  python3 portable.py
  python3 mixed-input.py
  shasum -a 256 -c "$v/input-sha256.txt"
The original five integral generators and the quaternion splitting giving
the finite coset action are in the existing homology verification files.
The matrices in matrices.txt are the five original matrices in coarse-3.g.
chain.m constructs the four-generator parabolic presentation's six successive
subgroups, retains all generator maps and rewrites actual group elements.
The 1693-relator presentation of the parabolic itself is produced by parent.g.
Schreier choices can depend on CAS version. The saved inputs retain the
choices used in the manuscript and in the independent replay.

At the separate line-stabilizer levels 3906 and 11718 run five-lines.m
with job:=0 and job:=1. The abelian invariants are [6] and [2,2,2].
