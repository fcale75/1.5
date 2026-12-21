import ACSP.ProjectiveTrace
import ACSP.WildCancellation

/-! # Comparison of two representations only on wild inertia -/
namespace ACSP.Hecke.Wild
open Matrix
noncomputable section
variable {G k : Type} [Group G] [Field k]

theorem scalar_transfer (σ : G →* GL (Fin 2) k) (τ : G →* GL (Fin 2) ℂ)
    (ι : k →+* ℂ) (fin : Finite τ.range)
    (tr : ∀ g, (τ g).val.trace = ι (σ g).val.trace)
    (sc : ∀ g, ∃ c : k, (σ g).val = c • (1 : Matrix (Fin 2) (Fin 2) k) ∧
      ∃ n : ℕ, Odd n ∧ c^n = 1) (g : G) :
    ∃ c : ℂ, (τ g).val = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      ∃ n : ℕ, Odd n ∧ c^n = 1 := by
  have test : ScalarTrace (fun x => (τ x).val.trace) := by
    intro x
    obtain ⟨c,hc,-⟩ := sc x
    simp only [tr]
    simp only [_root_.map_pow,Units.val_pow_eq_pow_val,hc,smul_pow,one_pow,
      trace_smul,trace_one,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul,map_mul,map_ofNat]
    ring
  obtain ⟨a,ha⟩ := scalar_of_trace τ fin test g
  obtain ⟨c,hc,n,odd,pow⟩ := sc g
  have e := tr g
  simp only [ha,hc,trace_smul,trace_one,Fintype.card_fin,Nat.cast_ofNat,
    smul_eq_mul,map_mul,map_ofNat] at e
  refine ⟨a,ha,n,odd,?_⟩
  rw [mul_right_cancel₀ two_ne_zero e,← map_pow,pow,map_one]

end
end ACSP.Hecke.Wild

namespace ACSP.FiniteIdeles.WildReciprocity
open NumberField IsDedekindDomain Hecke Matrix
attribute [local instance] Hermitian.PrimeTopology.field Hermitian.PrimeTopology.charZero proper
noncomputable section
variable {F : Type} [Field F] [NumberField F] {R : Reciprocity F}
    {v : HeightOneSpectrum (𝓞 F)} {p : ℕ}
local notation "K" => PadicAlgCl 2

theorem Scalar.odd_order {ρ : Galois F →* GL (Fin 2) K} (sc : Scalar R v ρ)
    (prime : p.Prime) (odd : Odd p) (over : (p : 𝓞 F) ∈ v.asIdeal)
    (ct : ∀ i j, Continuous (fun g => (ρ g).val i j)) (g : R.wild v) :
    ∃ c : K, (ρ g.val).val = c • (1 : Matrix (Fin 2) (Fin 2) K) ∧
      ∃ n : ℕ, Odd n ∧ c^n = 1 := by
  let σ := ρ.comp (R.wild v).subtype
  have lc := R.smooth_at_odd prime odd over ρ ct
  let N : OpenNormalSubgroup (R.wild v) := ⟨⟨σ.ker,lc.isOpen_fiber 1⟩,σ.normal_ker⟩
  obtain ⟨b,hb⟩ := R.powers v p prime over N
  change σ.ker.index = p^b at hb
  obtain ⟨c,hc⟩ := sc g
  refine ⟨c,hc,p^b,odd.pow,?_⟩
  have pow : (ρ g.val).val ^ (p^b) = 1 := by
    have e := MonoidHom.mem_ker.mp (σ.ker.pow_index_mem g)
    rw [hb,map_pow] at e
    exact (Units.val_pow_eq_pow_val _ _).symm.trans (congrArg Units.val e)
  rw [hc,smul_pow,one_pow] at pow
  exact smul_left_injective K (one_ne_zero : (1 : Matrix (Fin 2) (Fin 2) K) ≠ 0)
    (pow.trans (one_smul K _).symm)

end
end ACSP.FiniteIdeles.WildReciprocity
