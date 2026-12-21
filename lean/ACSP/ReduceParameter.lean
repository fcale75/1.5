import ACSP.LocalParameter
import ACSP.OddRootLift

/-!
# Reduction of smooth additive characters

Every value of a smooth character is killed by a power of the
residue prime. Consequently reduction in any other characteristic
preserves nontriviality.
-/
namespace ACSP.Sp.Parameter
open Filter Topology
noncomputable section
variable {P k R : Type} [NontriviallyNormedField P] [Field k] [CommRing R] [IsDomain R]
    (σ : R →+* k) {χ : Multiplicative P →* Rˣ}

def reduce (χ : Multiplicative P →* Rˣ) : Multiplicative P →* kˣ :=
  (Units.map σ.toMonoidHom).comp χ

omit [IsDomain R] in
theorem reduce_lc (lc : IsLocallyConstant (fun a : P => χ (.ofAdd a))) :
    IsLocallyConstant (fun a : P => reduce σ χ (.ofAdd a)) :=
  lc.comp (Units.map σ.toMonoidHom)

omit [IsDomain R] in
theorem power {p : ℕ} (decay : ‖(p:P)‖ < 1)
    (lc : IsLocallyConstant (fun a : P => χ (.ofAdd a))) (x : P) :
    ∃ n : ℕ, χ (.ofAdd x) ^ (p^n) = 1 := by
  have lim : Tendsto (fun n : ℕ => (p:P)^n * x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one decay).mul_const x
  obtain ⟨n,h⟩ := (lim.eventually (lc.eventually_eq 0)).exists
  refine ⟨n,?_⟩
  change χ (.ofAdd ((p:P)^n*x)) = χ (.ofAdd 0) at h
  rw [← map_pow,← ofAdd_nsmul,nsmul_eq_mul,Nat.cast_pow,h,ofAdd_zero,map_one]

theorem reduce_ne {p : ℕ} (decay : ‖(p:P)‖ < 1) (nk : (p:k) ≠ 0)
    (lc : IsLocallyConstant (fun a : P => χ (.ofAdd a)))
    (nt : ∃ a, χ (.ofAdd a) ≠ 1) :
    ∃ a, reduce σ χ (.ofAdd a) ≠ 1 := by
  obtain ⟨a,h⟩ := nt
  obtain ⟨n,e⟩ := power decay lc a
  refine ⟨a,fun eq => h (Units.ext ?_)⟩
  exact Balls.odd_root σ (d := p^n) (by rw [Nat.cast_pow]; exact pow_ne_zero _ nk)
    (by rw [← Units.val_pow_eq_pow_val,e,Units.val_one]) (congrArg Units.val eq)

end
end ACSP.Sp.Parameter
