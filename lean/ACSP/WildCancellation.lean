import ACSP.WildDeterminant
import ACSP.PrincipalMap

/-! # A single twist at the ramified place

For scalar wild inertia of order 2n+1, the nth power of the
determinant is the inverse scalar. Every cancelling character gives
the same twist on principal units of the division algebra.
-/
namespace ACSP.FiniteIdeles.WildReciprocity
open NumberField IsDedekindDomain Hecke Matrix ClassSet
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero proper
noncomputable section
variable {F : Type} [Field F] [NumberField F] {R : Reciprocity F}
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
local notation "K" => PadicAlgCl 2
local notation "Z" => (v.adicCompletion F)ˣ

def Scalar (R : Reciprocity F) (v : HeightOneSpectrum (𝓞 F))
    (ρ : Galois F →* GL (Fin 2) K) : Prop :=
  ∀ g : R.wild v, ∃ c : K, (ρ g.val).val = c • (1 : Matrix (Fin 2) (Fin 2) K)

def Cancels (u : WildReciprocity R v) (ρ : Galois F →* GL (Fin 2) K)
    (χ : Z →* Kˣ) : Prop :=
  ∀ g : R.wild v, (χ (u.units g)).val • (ρ g.val).val = 1

variable {u : WildReciprocity R v} {ρ : Galois F →* GL (Fin 2) K}
    {χ ψ : (v.adicCompletion F)ˣ →* (PadicAlgCl 2)ˣ}

theorem Cancels.scalar (h : u.Cancels ρ χ) : Scalar R v ρ := by
  intro g
  refine ⟨(χ (u.units g)).val⁻¹,?_⟩
  exact (inv_smul_smul₀ (χ (u.units g)).ne_zero (ρ g.val).val).symm.trans
    (congrArg ((χ (u.units g)).val⁻¹ • ·) (h g))

theorem exists_cancel (u : WildReciprocity R v) (prime : p.Prime) (odd : Odd p)
    (over : (p : 𝓞 F) ∈ v.asIdeal) (ct : ∀ i j, Continuous (fun g => (ρ g).val i j))
    (sc : Scalar R v ρ) :
    ∃ δ : Z →* Kˣ, IsLocallyConstant δ ∧
      (∀ g : R.wild v, (ρ g.val).val.det = (δ (u.units g)).val) ∧
      ∃ n : ℕ, Nat.card (ρ.comp (R.wild v).subtype).range = 2*n+1 ∧ u.Cancels ρ (δ^n) := by
  let σ := ρ.comp (R.wild v).subtype
  have lc := R.smooth_at_odd prime odd over ρ ct
  obtain ⟨δ,sm,d⟩ := u.determinant ρ ct lc
  let N : OpenNormalSubgroup (R.wild v) := ⟨⟨σ.ker,lc.isOpen_fiber 1⟩,σ.normal_ker⟩
  obtain ⟨b,hb⟩ := R.powers v p prime over N
  have o : Odd σ.ker.index := by
    change σ.ker.index = p^b at hb
    rw [hb]
    exact odd.pow
  obtain ⟨n,hn⟩ := o
  refine ⟨δ,sm,d,n,(Subgroup.index_ker σ).symm.trans hn,fun g => ?_⟩
  have pow : (ρ g.val).val ^ (2*n+1) = 1 := by
    have e := MonoidHom.mem_ker.mp (σ.ker.pow_index_mem g)
    rw [hn,map_pow] at e
    exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val e)
  obtain ⟨c,hc⟩ := sc g
  rw [MonoidHom.pow_apply,Units.val_pow_eq_pow_val,← d,hc,det_smul,Fintype.card_fin,
    det_one,mul_one,smul_smul,← pow_mul,← pow_succ]
  rwa [hc,smul_pow,one_pow] at pow

theorem Cancels.agree {D : Type} [NormedDivisionRing D] [IsUltrametricDist D]
    (h : u.Cancels ρ χ) (k : u.Cancels ρ ψ) (prime : p.Prime)
    (over : (p : 𝓞 F) ∈ v.asIdeal) (small : ‖(p:D)‖ < 1)
    (ν : Dˣ →* Z) (ct : Continuous ν) {d : Dˣ} (hd : d ∈ principalUnits D) :
    χ (ν d) = ψ (ν d) := by
  have : Fact p.Prime := ⟨prime⟩
  have lt : ‖(p:v.adicCompletion F)‖ < 1 := by
    have e := (FinitePlace.norm_lt_one_iff_mem F v _).mpr over
    change ‖algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F (p:𝓞 F))‖ < 1 at e
    rwa [map_natCast,map_natCast] at e
  obtain ⟨g,eq⟩ := u.principal (ν d) (principal_map small lt ν ct hd)
  rw [← eq]
  exact Units.ext (smul_left_injective K (ρ g.val).isUnit.ne_zero ((h g).trans (k g).symm))

end
end ACSP.FiniteIdeles.WildReciprocity
