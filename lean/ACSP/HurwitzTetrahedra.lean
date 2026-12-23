import ACSP.HurwitzStandardFaces

/-!
# The two tetrahedra at the standard edge

The following five frame matrices give all three required faces
for each tetrahedron. The face with third vertex W is shared.
-/
namespace ACSP.Hurwitz.Arithmetic
noncomputable section
open Quaternion

set_option maxHeartbeats 2500000

def X : Linear := checked (T 0 i * I₀) (by decide +kernel)
def Y : Linear := checked (T (1+i) (-1) * I₀) (by decide +kernel)
def W : Linear := checked (T 1 (σ^2) * I₀) (by decide +kernel)
def Z : Linear := checked (T σ (-σ) * I₀) (by decide +kernel)

theorem face_Z : Face (point 1) (point lifts.w) (point Z) :=
  frame_test 1 1 lifts.w Z (by decide +kernel)

theorem face_W : Face (point 1) (point lifts.w) (point W) :=
  (frame_test (T 1 (σ^2) * D 1 (-star σ)) 1 W lifts.w (by decide +kernel)).swap

theorem resolve_X : Resolved (point 1) (point lifts.w) (point X) := by
  refine .inr ⟨point W,face_W,?_,?_⟩
  · exact (frame_test (I₀ * T σ (-σ) * D i (-j)) lifts.w W X (by decide +kernel)).swap
  exact frame_test (T 0 i * D i (i * star σ)) 1 X W (by decide +kernel)

theorem resolve_Y : Resolved (point 1) (point lifts.w) (point Y) := by
  refine .inr ⟨point W,face_W,?_,?_⟩
  · exact (frame_test (I₀ * T σ (-σ) * D j 1) lifts.w W Y (by decide +kernel)).swap
  exact frame_test (T (1+i) (-1) * D i (star σ)) 1 Y W (by decide +kernel)


end
end ACSP.Hurwitz.Arithmetic
