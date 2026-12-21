import ACSP.LocalPair

/-!
# Forcing ramification using only a fixed local quaternionic subgroup

The method needs no local coordinates on the full orbit. Move the
base point inside a fixed division quaternionic plane near the chosen
place, then use openness of the division condition in the ambient group.
-/
namespace ACSP.Cayley.Double.Coordinates
open Matrix Hermitian Filter Topology
open scoped Matrix
noncomputable section

variable {K D O : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Ring D] [StarRing D] [Algebra K D] [TopologicalSpace D] [IsTopologicalRing D]
    [ContinuousSMul K D] [ContinuousStar D] [T2Space D] [FiniteDimensional K D]
    [NoZeroDivisors D] [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O]
    (B : QuaternionModel K D) (C : Coordinates K D O) (d : Kˣ) (M : Composition K O)
local notation "H" => gram (D := D) (d : K)

include B in
theorem hit {W : Set (Mat D)} (hw : W ∈ 𝓝 1) :
    ∃ g : isometries H, g.val.val ∈ W ∧
      let p := conjugate g.val (Double.first D)
      M.division (C.incl (p 1 0)) (C.incl (p 0 2)) := by
  obtain ⟨u,v,h⟩ := C.exists_pair B M
  obtain ⟨g,hg,a,na,e,f⟩ := nearby_lines B d u (star v) hw
  refine ⟨g,hg,?_⟩
  dsimp only
  rw [e,f,star_star,map_smul,map_smul]
  exact M.division_smul na (mul_ne_zero na d.ne_zero) h

variable [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul K O]
    {A : Type} [One A] [TopologicalSpace A]

include B in
theorem force (cr : Continuous M.re) (cn : Continuous M.norm)
    {f : A → O × O} (ct : Continuous f)
    {δ : A → K} (cd : Continuous δ) (nd : δ 1 ≠ 0)
    (η : isometries H → A)
    (small : ∀ W ∈ 𝓝 (1:A), ∃ V ∈ 𝓝 (1 : Mat D), ∀ g : isometries H, g.val.val ∈ V → η g ∈ W)
    (action : ∀ g : isometries H, let p := conjugate g.val (Double.first D)
      f (η g) = (C.incl (p 1 0),C.incl (p 0 2))) :
    ∃ Z : Set A, IsOpen Z ∧ (1 : A) ∈ closure Z ∧
      ∀ a ∈ Z, δ a ≠ 0 ∧ M.division (f a).1 (f a).2 := by
  let U := {a : A | δ a ≠ 0}
  have ou : IsOpen U := isOpen_ne_fun cd continuous_const
  let V := {p : O × O | M.division p.1 p.2}
  refine ⟨U ∩ f ⁻¹' V,ou.inter ((M.open_division cr cn).preimage ct),?_,fun _ ha => ha⟩
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨R,hr,sub⟩ := small _ (inter_mem hW (ou.mem_nhds nd))
  obtain ⟨g,hg,div⟩ := C.hit B d M hr
  obtain ⟨gw,gu⟩ := sub g hg
  refine ⟨η g,gw,gu,?_⟩
  change f (η g) ∈ V
  rw [action]
  exact div

end
end ACSP.Cayley.Double.Coordinates
