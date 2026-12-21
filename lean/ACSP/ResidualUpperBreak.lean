import ACSP.TraceSwan
import ACSP.WildParameterDepth

/-! # The last positive upper break survives reduction at an odd place

The only comparison needed on wild inertia is equality of the kernels.
The finite extension, uniformizer and last lower break are unchanged. -/
namespace ACSP.LocalInertia
open Matrix
noncomputable section
variable {K k l : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [Field k] [Field l] {d : ℚ}
    {α : Gal(AlgebraicClosure K/K) →* GL (Fin 2) k}
    {β : Gal(AlgebraicClosure K/K) →* GL (Fin 2) l}

theorem UpperBreak.of_kernel (h : UpperBreak α d)
    (eq : ∀ g ∈ wild K, α g = 1 ↔ β g = 1) : UpperBreak β d := by
  obtain ⟨E,u,b,fd,gal,mem,pos,small,mx,lt,⟨g,hg,ne⟩,stop,ratio⟩ := h
  exact ⟨E,u,b,fd,gal,mem,pos,small,mx,lt,⟨g,hg,mt (eq g hg.1).mpr ne⟩,
    fun x hx => (eq x hx.1).mp (stop x hx),ratio⟩

theorem UpperBreak.nontrivial (h : UpperBreak α d) : ∃ g ∈ wild K, α g ≠ 1 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨g,hg,ne⟩,_⟩ := h
  exact ⟨g,hg.1,ne⟩

end
end ACSP.LocalInertia

namespace ACSP.FiniteIdeles
open NumberField IsDedekindDomain Filter Topology Matrix QuadraticForms LocalInertia
open Hecke Hecke.Wild OddDivision Arithmetic.FiniteIsometries Hermitian
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
noncomputable section
variable {F k : Type} [Field F] [NumberField F] [Field k] [CharP k 2]
    {v : HeightOneSpectrum (𝓞 F)} {d : ℚ}
local notation "K" => PadicAlgCl 2
local notation "R" => quadraticReciprocity F
local notation "L" => v.adicCompletion F
variable {π : order (PadicAlgCl 2) →+* k}
    {ρ : Galois F →* GL (Fin 2) (PadicAlgCl 2)}
    {σ : Galois F →* GL (Fin 2) k}


theorem ReductionAtPrimes.wild_kernel (h : ReductionAtPrimes π ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (lc : IsLocallyConstant σ) (odd : (2 : 𝓞 F) ∉ v.asIdeal)
    (g : Galois F) (hg : g ∈ (R).wild v) : ρ g = 1 ↔ σ g = 1 := by
  obtain ⟨m,hm,pm⟩ := odd_order_mod lc odd hg
  obtain ⟨n,hn,pn⟩ := residual_wild_order (below_prime v) (odd_below odd) (below_mem v) ct ⟨g,hg⟩
  exact ⟨(h.all ct lc g).reduce_identity hm pm,(h.all ct lc g).lift_identity hn pn⟩

theorem ReductionAtPrimes.break_iff (h : ReductionAtPrimes π ρ σ)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (lc : IsLocallyConstant σ) (odd : (2 : 𝓞 F) ∉ v.asIdeal) :
    UpperBreak (ρ.comp ((R).decomposition v)) d ↔ UpperBreak (σ.comp ((R).decomposition v)) d := by
  have eq (g : Gal(AlgebraicClosure L/L)) (hg : g ∈ wild L) :
      ρ ((R).decomposition v g) = 1 ↔ σ ((R).decomposition v g) = 1 :=
    h.wild_kernel ct lc odd _ ⟨g,hg,rfl⟩
  exact ⟨fun b => b.of_kernel eq, fun b => b.of_kernel fun g hg => (eq g hg).symm⟩

end
end ACSP.FiniteIdeles
