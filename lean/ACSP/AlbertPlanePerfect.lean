import ACSP.AlbertExponent
import ACSP.SignaturePerfect

/-! # Characters vanish on quaternionic planes in the rational Albert group -/
namespace ACSP.Cayley.Double.Corner
open Matrix Entries Module
noncomputable section
variable {F O : Type} [Field F] [NumberField F] [NumberField.IsTotallyReal F] [NonAssocRing O] [Module F O] [StarRing O]
    [IsScalarTower F O O] [SMulCommClass F O O]
    {d : Fˣ} {S : ScalarStar F O}
local notation "J" => space (weights d) S
local notation "G" => automorphisms (weights d) S
local notation "e" => (fun i : Fin 3 => (axisIn i 1 : J))

open Hermitian Hermitian.QuaternionModel Arithmetic
open scoped Quaternion

variable {A : Type} [CommGroup A] {D : Type} [DivisionRing D] [StarRing D] [Algebra F D]


open Arithmetic.FiniteIsometries
variable (ξ : F →+* ℝ)
    (neg : ξ d.val < 0) (other : ∀ ν : F →+* ℝ, ν ≠ ξ → 0 < ν d.val)

include neg other in
theorem plane_kill (B : QuaternionModel F D) (hd : B.definite)
    (f : isometries (gram (D := D) (d:F)) →* A)
    (a : isometries (gram (D := D) (d:F))) : f a = 1 := by
  have : CharZero D := (RingHom.charZero_iff (algebraMap F D).injective).mp inferInstance
  have positive : ∀ i, i ≠ 0 → rowWeights d i = 1 := by
    intro i ne
    fin_cases i <;> first | rfl | exact (ne rfl).elim
  have eq : firstTwo (rowWeights d) = ![d,1] := by
    funext i
    fin_cases i <;> rfl
  have := perfect_by_binary B hd (QuadraticForms.reduced_norm F) (rowWeights d)
    (σ := ξ) neg positive (by rw [eq]; exact binary_characters B hd neg other)
  obtain ⟨g,rfl⟩ := (columnEquiv B d).surjective a
  exact Abelianization.commutator_subset_ker (f.comp (columnEquiv B d).toMonoidHom)
    Group.IsPerfect.mem_commutator

variable [Nontrivial O] [FiniteDimensional F O] (M : Composition F O)
    (pos : ∀ ν : F →+* ℝ, ∀ x : O, x ≠ 0 → 0 < ν (M.norm x)) (dim : finrank F O = 8)
set_option maxHeartbeats 1400000
include pos dim neg other

theorem pair_kill (χ : G →* A) (v w : F × O) (nv : form M v v ≠ 0)
    (eq : form M w w = form M v v) :
    ∃ a : G, χ a = 1 ∧ ∀ y, a.val (block d S y) =
      block d S (Orthogonal.reflect (form M) v (Orthogonal.reflect (form M) w y)) := by
  have ani (x) (n : x ≠ 0) : M.norm x ≠ 0 := (map_ne_zero ξ).mp (pos ξ x n).ne'
  obtain ⟨P,a,b,mv,mw⟩ := Composition.containing_pair dim ani v.2 w.2
  obtain ⟨C,inc,_⟩ := P.doubling dim (Composition.trace_regular ani) a b
  have := division M ξ pos C
  let _ := P.divisionRing
  have hd : P.model.definite := by
    intro ν
    have p (y : O) (n : -M.norm y ≠ 0) : ν (-M.norm y) < 0 := by
      rw [map_neg]
      apply neg_neg_of_pos
      apply pos ν y
      intro hy
      apply n
      rw [hy,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,neg_zero]
    exact ⟨p P.i a,p P.j b⟩
  obtain ⟨u,act⟩ := rotate_block (d := d) (S := S) C M P.model v w
    (by rw [inc]; exact mv) (by rw [inc]; exact mw) nv eq
  refine ⟨C.subgroup P.model d S u,?_,act⟩
  exact plane_kill ξ neg other P.model hd (χ.comp (C.subgroup P.model d S)) u

theorem axis_kill (χ : G →* A) (g : G) : ∃ b : G, χ b = 1 ∧ b.val (e 2) = g.val (e 2) := by
  let norms := QuadraticForms.reduced_norm F
  obtain ⟨x,real,nl,tot,pr⟩ := axis_chart M ξ pos neg other g
  have ani (y) (n : y ≠ 0) : M.norm y ≠ 0 := (map_ne_zero ξ).mp (pos ξ y n).ne'
  obtain ⟨P,pa,pb,mv,mw⟩ := Composition.containing_pair dim ani (x 0) (x 1)
  obtain ⟨C,inc,_⟩ := P.doubling dim (Composition.trace_regular ani) pa pb
  have := division M ξ pos C
  let _ := P.divisionRing
  have hd : P.model.definite := by
    intro ν
    have p (y : O) (n : -M.norm y ≠ 0) : ν (-M.norm y) < 0 := by
      rw [map_neg]
      apply neg_neg_of_pos
      apply pos ν y
      intro hy
      apply n
      rw [hy,show M.norm 0 = 0 by simpa using M.norm_smul 0 0,neg_zero]
    exact ⟨p P.i pa,p P.j pb⟩
  have mem (i : Fin 3) : x i ∈ LinearMap.range C.incl := by
    rw [inc]
    fin_cases i
    · exact mv
    · exact mw
    · exact real.symm ▸ P.scalar_mem (M.re (x 2))
  choose z hz using mem
  obtain ⟨y,ny⟩ := norms.model hd ξ _ (div_ne_zero d.ne_zero nl) tot
  obtain ⟨u,hu⟩ := axis_to_projector (d := d) (S := S) P.model C M x z hz nl y ny
  exact ⟨C.subgroup P.model d S u,
    plane_kill ξ neg other P.model hd (χ.comp (C.subgroup P.model d S)) u,
    Subtype.ext (hu.trans pr)⟩


end
end ACSP.Cayley.Double.Corner
