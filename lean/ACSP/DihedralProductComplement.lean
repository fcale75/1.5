import ACSP.DihedralProductPairing

/-! # A complement adapted to a single coordinate -/
namespace ACSP.Arithmetic.Dihedral.RankOne
open Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℤ_[p]
local notation "vec" => (Fin 2 → ZMod p)
local notation "red" => (RingHom.mapMatrix (m := Fin 2) (PadicInt.toZMod (p := p)))
variable {I : Type} [Fintype I] [DecidableEq I]
    {k V T M : Type} [Field k] [AddCommGroup V] [Module k V] [Group T] [AddCommGroup M]
    {D : OddTheta p k V T M} {e : (I → Fin 2 → ZMod p) ≃+ M} {τ : Equiv.Perm I}

abbrev Others (p : ℕ) {I : Type} (i : I) := {j : I // j ≠ i} → ZMod p

def assemble (i : I) : (Others p i × ZMod p) ≃ (I → ZMod p) :=
  (Equiv.prodComm _ _).trans (Equiv.piSplitAt i (fun _ => ZMod p)).symm

omit [Fact p.Prime] [Fintype I] in
theorem assemble_self (i : I) (x : Others p i × ZMod p) : assemble i x i = x.2 := by
  simp [assemble,Equiv.piSplitAt_symm_apply]

omit [Fact p.Prime] [Fintype I] in
theorem assemble_other (i : I) (x : Others p i × ZMod p) (j : I) (h : j ≠ i) :
    assemble i x j = x.1 ⟨j,h⟩ := by
  simp [assemble,Equiv.piSplitAt_symm_apply,h]

omit [Fintype I] [DecidableEq I] in
def kernel (b : Mat) (e : (I → vec) ≃+ M) : AddSubgroup M where
  carrier := {x | ∀ i, (red) b *ᵥ (e.symm x i) = 0}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro x y hx hy i
    rw [map_add,Pi.add_apply,mulVec_add,hx i,hy i,zero_add]
  neg_mem' := by
    intro x hx i
    rw [map_neg,Pi.neg_apply,mulVec_neg,hx i,neg_zero]

namespace TwoBases
variable {b : Matrix (Fin 2) (Fin 2) ℤ_[p]} (d : TwoBases b)
variable (e)

def representative (i : I) (x : Others p i × ZMod p) :=
  e (fun j => d.point (assemble i x j) 0)

omit [Fintype I] in
theorem injective (i : I) : Function.Injective (d.representative e i) := by
  intro x y h
  have a := e.injective h
  apply (assemble i).injective
  funext j
  exact ((d.point_eq _ _ _ _).mp (congrFun a j)).1

omit [Fintype I] in
theorem decompose (i : I) (x : M) : ∃ l ∈ kernel b e,
    ∃ r ∈ Set.range (d.representative e i), x = l+r := by
  choose u v h using fun j => d.point_surj (e.symm x j)
  refine ⟨e (fun j => d.point 0 (v j)),?_,_,⟨(assemble i).symm u,rfl⟩,?_⟩
  · intro j
    rw [AddEquiv.symm_apply_apply]
    exact d.killed _
  · rw [representative,Equiv.apply_symm_apply,← map_add]
    apply e.symm.injective
    rw [AddEquiv.symm_apply_apply]
    funext j
    exact (h j).trans (d.point_split _ _)

def complement [IsAlgClosed k] (i : I) (h : ProductPairing D e τ)
    (dim : Module.finrank k V = p ^ Fintype.card I) :
    D.Complement (kernel b e) (Others p i) where
  rep := d.representative e i
  inj := d.injective e i
  iso := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact d.isotropic h _ _
  sum := d.decompose e i
  dim := by
    rw [Fintype.card_congr (assemble (p := p) i),Fintype.card_fun,ZMod.card,dim]
  odd := by
    unfold Others
    rw [Fintype.card_fun,ZMod.card]
    exact D.odd.pow

end TwoBases
end
end ACSP.Arithmetic.Dihedral.RankOne
