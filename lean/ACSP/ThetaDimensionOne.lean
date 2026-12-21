import ACSP.ThetaSections
import ACSP.ThetaKernelDegree

/-! # The dimension at level one from the universal theta matrix and the general degree bound -/
namespace ACSP.Inversion
open Module TensorProduct HamiltonCurve
noncomputable section
variable {k R T K U L V M J X I W : Type} [Field k] [CommRing R] [Algebra k R]
    [Group T] [Group K] [Group U] [Group L] [Group V] [Group M]
    {E : ThetaExtension R T K} {E' : ThetaExtension (R ⊗[k] R) U L}
    {E'' : ThetaExtension (R ⊗[k] (R ⊗[k] R)) V M}
    {Y : ThetaBaseChange E E' E''}
    [Fintype J] [DecidableEq J] [Nonempty J] [AddCommGroup X]
    [AddCommGroup W] [Module k W] [FiniteDimensional k R] [CharP k 2] [IsAlgClosed k]


omit [CharP k 2] [IsAlgClosed k] [FiniteDimensional k R] in
theorem universal_lower {Ω : PolarizationDuality k R} {P : UniversalTheta Ω E E'}
    (D : P.WeightOne J) : finrank k R ≤ Fintype.card J ^ 2 := by
  have eq := top_unique (ThetaMatrix.span D.relation D.inverse Ω.left)
  have h := finrank_range_le_card (R := k) (ThetaMatrix.entries (D.ρ P.s))
  change finrank k (Submodule.span k (Set.range (ThetaMatrix.entries (D.ρ P.s)))) ≤ _ at h
  rw [eq,finrank_top,Fintype.card_prod] at h
  rwa [sq]

omit [CharP k 2] [IsAlgClosed k] [FiniteDimensional k R] in
theorem KernelDegree.nontrivial {ι : (R →ₐ[k] k) ↪ X} {d n : ℕ}
    (h : KernelDegree ι n d) (pos : 0 < d) : Nontrivial R := by
  obtain ⟨S,_,_,_,_,_,_,_,_,eq⟩ := h
  have : Nontrivial S :=
    (Module.finrank_pos_iff_of_free k S).mp (by rw [← eq]; exact pow_pos pos _)
  exact (algebraMap R S).domain_nontrivial

theorem ThetaBaseChange.Sections.dimension (D : Y.Sections J) (b : Basis J k W)
    (q : OddIsogeny k I X) (ι : (R →ₐ[k] k) ↪ X) (zero : ∀ f, ι f = 0)
    (perfect : Y.Perfect) (h : KernelDegree ι 1 (finrank k W)) :
    finrank k W ^ 2 = finrank k R := by
  have := h.nontrivial (by rw [finrank_eq_card_basis b]; exact Fintype.card_pos)
  have unique : Unique {x : X // (1 : ℕ) • x = 0} :=
    { default := ⟨0,smul_zero _⟩
      uniq x := Subtype.ext ((one_smul ℕ x.val).symm.trans x.property) }
  apply le_antisymm
  · have card : Nat.card {x : X // (1 : ℕ) • x = 0} = 1 := by
      rw [Nat.card_eq_fintype_card,Fintype.card_unique]
    simpa only [card,one_mul] using h.bound odd_one zero
  obtain ⟨Ω,P,_,_,same⟩ := Y.universal_theta q 0 ι
    (fun x => by rw [zero x,smul_zero]) perfect
  rw [finrank_eq_card_basis b]
  exact universal_lower (D.weight same)

end
end ACSP.Inversion
