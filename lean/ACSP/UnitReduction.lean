import ACSP.SimTorus
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# One generator for a local unit character and a fixed reduction

A locally constant character factors through some reduction of
the integral units. At an odd prime the image of that reduction
is cyclic. Increasing the level, one generator works for the
character and for a prescribed reduction simultaneously.
-/
namespace ACSP.TwoLines.LocalUnits
open PadicInt
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k]

def red (p : ℕ) [Fact p.Prime] (n : ℕ) : ℤ_[p]ˣ →* (ZMod (p^n))ˣ :=
  Units.map (toZModPow n).toMonoidHom

theorem lower {m n : ℕ} (le : m ≤ n) : (red p n).ker ≤ (red p m).ker := by
  intro x hx
  have h : toZModPow n x.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hx)
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change toZModPow m x.val = 1
  rw [← zmod_cast_comp_toZModPow m n le,RingHom.comp_apply,h,map_one]

theorem separates {x : ℤ_[p]ˣ} (ne : x ≠ 1) : ∃ n : ℕ, red p n x ≠ 1 := by
  by_contra! h
  apply ne
  apply Units.ext
  apply ext_of_toZModPow.mp
  intro n
  rw [Units.val_one,map_one]
  exact congrArg Units.val (h n)

theorem closed_kernel (n : ℕ) : IsClosed ((red p n).ker : Set ℤ_[p]ˣ) := by
  have eq : ((red p n).ker : Set ℤ_[p]ˣ) =
      {x | ‖x.val - 1‖ ≤ (p:ℝ)^(-(n:ℤ))} := by
    ext x
    simp only [SetLike.mem_coe,MonoidHom.mem_ker,Set.mem_ofPred_eq,norm_le_pow_iff_mem_span_pow,
      ← ker_toZModPow,RingHom.mem_ker,map_sub,map_one,sub_eq_zero]
    exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
  rw [eq]
  exact isClosed_le (Units.continuous_val.sub continuous_const).norm continuous_const

theorem level {χ : ℤ_[p]ˣ →* kˣ} (lc : IsLocallyConstant χ) :
    ∃ n : ℕ, (red p n).ker ≤ χ.ker := by
  let U := fun n => ((red p n).ker : Set ℤ_[p]ˣ)ᶜ
  have dir : Monotone U := fun _ _ le => Set.compl_subset_compl.mpr (lower le)
  have cp : IsCompact (χ.ker : Set ℤ_[p]ˣ)ᶜ := (lc.isOpen_fiber 1).isClosed_compl.isCompact
  have cover : (χ.ker : Set ℤ_[p]ˣ)ᶜ ⊆ ⋃ n, U n := by
    intro x hx
    obtain ⟨n,h⟩ := separates (show x ≠ 1 from fun e => hx (e ▸ χ.ker.one_mem))
    exact Set.mem_iUnion.mpr ⟨n,h⟩
  obtain ⟨n,hn⟩ := cp.elim_directed_cover U (fun n => (closed_kernel n).isOpen_compl)
    cover dir.directed_le
  exact ⟨n,Set.compl_subset_compl.mp hn⟩

theorem exponent (u : ℤ_[p]ˣ) (n : ℕ) :
    red p (n+1) u ^ (p^n * (p-1)) = 1 := by
  rw [← Nat.totient_prime_pow_succ hp.out,← ZMod.card_units_eq_totient]
  exact pow_card_eq_one

theorem generator (odd : p ≠ 2) {χ : ℤ_[p]ˣ →* kˣ} (lc : IsLocallyConstant χ)
    (m : ℕ) : ∃ (g : ℤ_[p]ˣ) (n : ℕ), χ g ^ (p^n * (p-1)) = 1 ∧
      ∀ u, ∃ i : ℕ, χ u = χ g ^ i ∧ red p m u = red p m g ^ i := by
  obtain ⟨r,hr⟩ := level lc
  let n := max m r
  let f := red p (n+1)
  have _ := ZMod.isCyclic_units_of_prime_pow p hp.out odd (n+1)
  obtain ⟨x,hx⟩ := IsCyclic.exists_monoid_generator (α := f.range)
  obtain ⟨g,hg⟩ := f.rangeRestrict_surjective x
  have le : f.ker ≤ χ.ker := (lower (show r ≤ n+1 by unfold n; omega)).trans hr
  refine ⟨g,n,?_,fun u => ?_⟩
  · rw [← map_pow]
    apply MonoidHom.mem_ker.mp
    apply le
    exact MonoidHom.mem_ker.mpr (by rw [map_pow]; exact exponent g n)
  obtain ⟨i,hi⟩ := (Submonoid.mem_powers_iff _ _).mp (hx (f.rangeRestrict u))
  rw [← hg,← map_pow] at hi
  have mem : u / g^i ∈ f.ker := by
    apply MonoidHom.mem_ker.mpr
    rw [map_div]
    exact div_eq_one.mpr (congrArg Subtype.val hi.symm)
  have a := MonoidHom.mem_ker.mp (le mem)
  have b := MonoidHom.mem_ker.mp (lower (show m ≤ n+1 by unfold n; omega) mem)
  rw [map_div,map_pow,div_eq_one] at a b
  exact ⟨i,a,b⟩

end
end ACSP.TwoLines.LocalUnits
