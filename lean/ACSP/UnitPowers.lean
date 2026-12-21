import ACSP.UnitReduction

/-! # A single unit generating all finite reductions -/
namespace ACSP.Sp.RankOne
open Picard Picard.Sim IsLocalRing Kernel
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open TwoLines.LocalUnits

theorem closed_reduction (u : ℤ_[p]ˣ) (n : ℕ) :
    IsClosed {x | red p n x = red p n u} := by
  have e : {x | red p n x = red p n u} =
      (fun x => x / u) ⁻¹' ((red p n).ker : Set ℤ_[p]ˣ) := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_preimage,SetLike.mem_coe,MonoidHom.mem_ker,
      map_div,div_eq_one]
  rw [e]
  exact (closed_kernel n).preimage (continuous_id.div' (continuous_const (y := u)))

def generators (p : ℕ) [Fact p.Prime] (n : ℕ) : Set ℤ_[p]ˣ :=
  {g | ∀ u, ∃ m : ℕ, red p n u = red p n g ^ m}

theorem generators_closed (n : ℕ) : IsClosed (generators p n) := by
  let S := red p n '' generators p n
  have e : generators p n = ⋃ x ∈ S, {g | red p n g = x} := by
    ext g
    constructor
    · exact fun h => Set.mem_iUnion₂.mpr ⟨_,⟨g,h,rfl⟩,rfl⟩
    intro h
    obtain ⟨_,⟨u,hu,rfl⟩,eq⟩ := Set.mem_iUnion₂.mp h
    change red p n g = red p n u at eq
    intro v
    rw [eq]
    exact hu v
  rw [e]
  apply (Set.toFinite S).isClosed_biUnion
  rintro _ ⟨u,_,rfl⟩
  exact closed_reduction u n

theorem lower_reduction {m n : ℕ} (le : m ≤ n) {u v : ℤ_[p]ˣ}
    (h : red p n u = red p n v) : red p m u = red p m v := by
  have e : u / v ∈ (red p n).ker := by rw [MonoidHom.mem_ker,map_div,h,div_self']
  have f := MonoidHom.mem_ker.mp (TwoLines.LocalUnits.lower le e)
  rwa [map_div,div_eq_one] at f

theorem unit_generator (hp : p ≠ 2) : ∃ g : ℤ_[p]ˣ, ∀ n, g ∈ generators p n := by
  have finite (s : Finset ℕ) :
      (Set.univ ∩ ⋂ n ∈ s, generators p n).Nonempty := by
    let m := s.sup id
    let f := red p m
    have := ZMod.isCyclic_units_of_prime_pow p (Fact.out) hp m
    obtain ⟨x,hx⟩ := IsCyclic.exists_monoid_generator (α := f.range)
    obtain ⟨g,hg⟩ := f.rangeRestrict_surjective x
    refine ⟨g,Set.mem_univ _,Set.mem_iInter₂.mpr fun n hn u => ?_⟩
    obtain ⟨k,hk⟩ := (Submonoid.mem_powers_iff _ _).mp (hx (f.rangeRestrict u))
    rw [← hg,← map_pow] at hk
    refine ⟨k,?_⟩
    rw [← map_pow]
    exact lower_reduction (show n ≤ m from Finset.le_sup (f := id) hn)
      (congrArg Subtype.val hk.symm)
  obtain ⟨g,_,h⟩ := isCompact_univ.inter_iInter_nonempty (generators p) generators_closed finite
  exact ⟨g,Set.mem_iInter.mp h⟩

theorem closed_powers {g : ℤ_[p]ˣ} (gen : ∀ n, g ∈ generators p n)
    {S : Set ℤ_[p]ˣ} (cl : IsClosed S) (powers : ∀ m : ℕ, g^m ∈ S) (u : ℤ_[p]ˣ) : u ∈ S := by
  let V := fun n => {x | red p n x = red p n u}
  have finite (s : Finset ℕ) : (S ∩ ⋂ n ∈ s, V n).Nonempty := by
    let m := s.sup id
    obtain ⟨k,hk⟩ := gen m u
    rw [← map_pow] at hk
    exact ⟨_,powers k,Set.mem_iInter₂.mpr fun n hn =>
      lower_reduction (show n ≤ m from Finset.le_sup (f := id) hn) hk.symm⟩
  obtain ⟨x,hx,h⟩ := cl.isCompact.inter_iInter_nonempty V (closed_reduction u) finite
  have e : x = u := by
    by_contra ne
    obtain ⟨n,nn⟩ := separates (div_ne_one.mpr ne)
    apply nn
    rw [map_div,div_eq_one]
    exact Set.mem_iInter.mp h n
  exact e ▸ hx

end
end ACSP.Sp.RankOne

