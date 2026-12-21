import ACSP.OrthogonalStabilizer
import ACSP.AlbertRationalPerfect

/-! # The nondegenerate five-dimensional subspace in a local Albert group -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module Hermitian
noncomputable section
variable {F O D : Type} [Field F] [CharZero F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O] [Nontrivial O]
    [Ring D] [StarRing D] [Algebra F D] (C : Coordinates F D O) (M : Composition F O)
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))

def cornerSpace : Submodule F (F × O) :=
  LinearMap.ker ((LinearMap.fst F D D).comp (C.pair.toLinearMap.comp (LinearMap.snd F F O)))

theorem complement_orthogonal (a : D) (x : F × O) (hx : x ∈ cornerSpace C) :
    form M (0,C.incl a) x = 0 := by
  change (C.pair x.2).1 = 0 at hx
  change 0 * x.1 + M.re (C.incl a * star x.2) = 0
  rw [zero_mul,zero_add]
  let y := C.incl a * star x.2
  have hy : (C.pair y).1 = 0 := by simp [y,C.mul,C.pair_incl,C.conj,hx]
  have eq : y + star y = 0 := by
    apply C.pair.injective
    rw [map_add,C.conj,map_zero]
    exact Prod.ext (by simp [hy]) (by simp)
  have ht : (2:F) * M.re y = 0 := by
    apply smul_left_injective F (one_ne_zero : (1:O) ≠ 0)
    dsimp only
    rw [← M.trace,eq,zero_smul]
  exact (mul_eq_zero.mp ht).resolve_left two_ne_zero

theorem corner_regular (nd : M.Nondegenerate) :
    ∀ x ∈ cornerSpace C, (∀ y ∈ cornerSpace C, form M x y = 0) → x = 0 := by
  intro x hx f
  have h (y : F × O) : form M x y = 0 := by
    let a := (C.pair y.2).1
    have mem : y - (0,C.incl a) ∈ cornerSpace C := by
      change (C.pair (y.2 - C.incl a)).1 = 0
      rw [map_sub,C.pair_incl,Prod.fst_sub,sub_self]
    have z := f _ mem
    rw [map_sub,form_symm M x (0,C.incl a),complement_orthogonal C M a x hx,sub_zero] at z
    exact z
  have rz : M.re 0 = 0 := by simpa using scalar_re M 0
  apply Prod.ext
  · have l : x.1*1 + M.re (x.2 * star 0) = 0 := h (1,0)
    simpa [rz] using l
  apply nd
  intro y
  have l : x.1*0 + M.re (x.2 * star (star y)) = 0 := h (0,star y)
  simpa using l

theorem corner_lengths (onto : ∀ a : F, a ≠ 0 → ∃ x : D, M.norm (C.incl x) = a)
    (v : F × O) (nv : form M v v ≠ 0) :
    ∃ w, form M w w = form M v v ∧ ∀ y ∈ cornerSpace C, form M w y = 0 := by
  obtain ⟨a,ha⟩ := onto _ nv
  exact ⟨(0,C.incl a),by rw [form_self]; simp [ha],complement_orthogonal C M a⟩

end
end ACSP.Cayley.Double.Corner
