import ACSP.NeatPrincipal
import ACSP.SimilitudeOrders

/-! # The neat principal subgroups are compact open pro-t groups -/
namespace ACSP.Picard.Sim
open Matrix Shear ClassSet LocalInertia IsUltrametricDist
open scoped Matrix
noncomputable section
attribute [local instance] ACSP.LocalInertia.closureNorm ACSP.LocalInertia.ultra
variable {t : ℕ} [Fact t.Prime] {I : Type}
local notation "Ω" => AlgebraicClosure ℚ_[t]
local notation "ι" => algebraMap ℚ_[t] (AlgebraicClosure ℚ_[t])
local notation "O" => PadicInt.subring t
local notation "r" => ‖(t:ℚ_[t])‖

theorem full_index_power {q : ℕ} (H : Subgroup (fullLevel t I q))
    (op : IsOpen (H : Set (fullLevel t I q))) : ∃ m : ℕ, H.index = t^m := by
  have nz : H.index ≠ 0 := by
    have h := full_index (k := ℚ) (Nat.cast_ne_zero.mpr (Fact.out : t.Prime).ne_zero) H op
    exact fun e => h (by rw [e,Nat.cast_zero])
  obtain ⟨m,u,hu,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd nz t (Fact.out : t.Prime).ne_one
  refine ⟨m,?_⟩
  suffices u = 1 by rw [e,this,mul_one]
  by_contra ne
  obtain ⟨p,hp,dv⟩ := Nat.exists_prime_and_dvd ne
  have pt : p ≠ t := fun h => hu (h ▸ dv)
  have : Fact p.Prime := ⟨hp⟩
  have np : (t : ZMod p) ≠ 0 := fun h =>
    pt ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : t.Prime)).mp
      ((ZMod.natCast_eq_zero_iff t p).mp h))
  exact full_index np H op ((ZMod.natCast_eq_zero_iff _ _).mpr
    (e.symm ▸ dvd_mul_of_dvd_right dv (t^m)))

structure NeatProLevel (K : Subgroup (GroupAt ℚ_[t] I)) : Prop where
  neat : NeatLevel K
  compact : CompactSpace K
  opened : IsOpen (K : Set (GroupAt ℚ_[t] I))
  disconnected : TotallyDisconnectedSpace K
  index : ∀ H : Subgroup K, IsOpen (H : Set K) → ∃ m : ℕ, H.index = t^m

theorem full_neat_pro [Finite I] (q : ℕ) : NeatProLevel (fullLevel t I q) :=
  ⟨full_neat q,full_compact q,full_open q,full_disconnected,full_index_power⟩

end
end ACSP.Picard.Sim

