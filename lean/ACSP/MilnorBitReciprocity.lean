import ACSP.MilnorSignSum

/-! # Hilbert reciprocity as an equality of additive maps on K₂ -/
namespace ACSP.Milnor
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles TwoLines
open Kernel Kubota Filter Topology TopologicalSpace QuadraticForms
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero
  FiniteIdeles.proper
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
variable {M : LocalGroups (HeightOneSpectrum (𝓞 F))}
    {R : Type} [Group R]

variable {P : Type} [Field P] [CharZero P] [Bilinear P]

def finiteBit (P : Type) [Field P] [CharZero P] [Bilinear P] : KTwo P →+ ZMod 2 where
  toFun z := Kernel.bit (hilbert P z)
  map_zero' := bit_zero.mpr (map_zero _)
  map_add' x y := by rw [map_add,bit_add (hilbert_two x) (hilbert_two y)]

variable (F) in
def finiteBits :
    KTwo F →+ (HeightOneSpectrum (𝓞 F) → ZMod 2) :=
  AddMonoidHom.pi fun v => (finiteBit (Kᵥ v)).comp (change (algebraMap F (Kᵥ v)))

theorem finiteBits_symbol (a b : Fˣ) (v : Pl) :
    finiteBits F (symbol a b) v = (hilbertAt v a b).toAdd := by
  change Kernel.bit (hilbert (Kᵥ v) (change (algebraMap F (Kᵥ v)) (symbol a b))) = _
  rw [change_symbol,hilbert_symbol]
  exact congrArg Multiplicative.toAdd (angle_parity _)

theorem bit_reciprocity [Fintype (F →+* ℝ)] (S : (Pl → ZMod 2) →+ ZMod 2)
    (ext : ∀ f, Function.HasFiniteSupport f → S f = ∑ᶠ i, f i)
    (z : KTwo F) : S (finiteBits F z) = ∑ σ : F →+* ℝ, realBit σ z := by
  apply induction _ z
  · simp
  · intro a b
    have fin : (Function.mulSupport (fun v : Pl => hilbertAt v a b)).Finite :=
      finiteHilbert_support a ((data F).δ b)
    have sub : Function.support (finiteBits F (symbol a b)) ⊆
        Function.mulSupport (fun v : Pl => hilbertAt v a b) := by
      intro v h e
      apply h
      rw [finiteBits_symbol,show hilbertAt v a b = 1 from e]
      rfl
    have h := congrArg Multiplicative.toAdd (hilbert_reciprocity a b)
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := fin.toFinset)
      (fun v hv => fin.mem_toFinset.mpr hv),finprod_eq_prod_of_fintype,
      toAdd_prod,toAdd_prod] at h
    rw [ext _ (fin.subset sub),finsum_eq_sum_of_support_subset _
      (sub.trans (fun v hv => fin.mem_toFinset.mpr hv))]
    simp only [finiteBits_symbol,realBit_symbol]
    exact h
  · intro t ht
    simp only [map_neg,ht,Finset.sum_neg_distrib]
  intro x y hx hy
  simp only [map_add,hx,hy,Finset.sum_add_distrib]

end
end ACSP.Milnor
