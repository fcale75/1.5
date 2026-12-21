import ACSP.SplitUnitIdeles

/-! # Bounding ray class groups with two primes split

Fix a level away from the two degree-one primes and require the two
primes above 2 to split completely. The conductor at the two degree-one
primes may be arbitrarily large. Every such quotient has bounded order.
-/
namespace ACSP.TwoLines.SplitPlaces
open NumberField IsDedekindDomain HeightOneSpectrum Auxiliary Arithmetic FiniteIdeles
open Hermitian LocalGroups
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] PrimeTopology.field PrimeTopology.charZero
variable {E : Type} [Field E] [NumberField E] {p : ℕ} [hp : Fact p.Prime]
local notation "Pl" => HeightOneSpectrum (𝓞 E)
local notation "Ad" => 𝔸ᶠ[E]ˣ
local notation "U" => ℤ_[p]ˣ
variable (P : SplitPlaces E p) (V : OpenSubgroup (𝔸ᶠ[E]ˣ))
local notation "ψ" => P.φ.comp P.σ.toRingHom

/-- A fixed level away from t,t' and no local restriction at v,v'.
The variable subgroup H may impose any level at t,t'. -/
structure RayConditions (H : Subgroup (𝔸ᶠ[E]ˣ)) : Prop where
  opened : IsOpen (H : Set Ad)
  principal : (data E).δ.range ≤ H
  level : ∀ x ∈ V, ∀ y : Ad, component P.t y = 1 → component P.t' y = 1 →
    (∀ r : Pl, r ≠ P.v → r ≠ P.v' → r ≠ P.t → r ≠ P.t' →
      component r y = component r x) → y ∈ H

theorem common_power : ∃ m : ℕ, 0 < m ∧ ∀ x ∈ (integral E).units, x^m ∈ V := by
  let C := (integral E).units
  let L := V.toSubgroup.comap C.subtype
  have cp : CompactSpace C := isCompact_iff_compactSpace.mp (integral_units E)
  have fl : Finite (C ⧸ L) := L.quotient_finite_of_isOpen (V.isOpen.preimage continuous_subtype_val)
  exact ⟨L.index,Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite,
    fun x hx => L.pow_index_mem ⟨x,hx⟩⟩

theorem remove_two (a : P.pairUnits) :
    ∃ x ∈ (integral E).units, ∀ r : Pl, r ≠ P.v → r ≠ P.v' →
      component r x = component r ((data E).δ a.val) := by
  let y := (data E).δ a.val
  let x := y / (atOnePlace P.v (component P.v y) * atOnePlace P.v' (component P.v' y))
  have out (r : Pl) (h : r ≠ P.v) (h' : r ≠ P.v') : component r x = component r y := by
    unfold x
    rw [map_div,map_mul,atOnePlace_away _ _ _ h,atOnePlace_away _ _ _ h',one_mul,div_one]
  refine ⟨x,(units_iff _).mpr ?_,out⟩
  intro r
  by_cases h : r = P.v ∨ r = P.v'
  · have eq : component r x = 1 := by
      unfold x
      rcases h with rfl|rfl
      · rw [map_div,map_mul,atOnePlace_same,atOnePlace_away _ _ _ P.moved.symm,mul_one,div_self']
      rw [map_div,map_mul,atOnePlace_same,atOnePlace_away _ _ _ P.moved,one_mul,div_self']
    apply WithZero.coe_injective
    rw [coe_val,← component_val,eq,Units.val_one,map_one,WithZero.coe_one]
  have eq := out r (not_or.mp h).1 (not_or.mp h).2
  have ok : val r y = 1 := (agrees r a.val).trans
    (a.property r (fun t => h (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using t)))
  apply WithZero.coe_injective
  rw [coe_val,← component_val,eq,component_val,← coe_val,ok]

variable {P V} {H : Subgroup (𝔸ᶠ[E]ˣ)}

theorem RayConditions.relation (h : P.RayConditions V H) {m : ℕ}
    (power : ∀ x ∈ (integral E).units, x^m ∈ V) {a : P.pairUnits} {u w : U}
    (hw : P.values a.val u w) : (u^m,w^m) ∈ H.comap P.pairMap := by
  obtain ⟨x,unit,out⟩ := P.remove_two a
  let z := (data E).δ a.val
  let y := P.pairMap (u,w)
  have eq : component P.t y = component P.t z :=
    (P.pairMap_first _).trans (localMap_value P.φ hw.1)
  have eq' : component P.t' y = component P.t' z :=
    (P.pairMap_second _).trans (localMap_value ψ hw.2)
  have mem : z^m / y^m ∈ H := by
    apply h.level _ (power x unit)
    · rw [map_div,map_pow,map_pow,eq,div_self']
    · rw [map_div,map_pow,map_pow,eq',div_self']
    intro r hr hr' ht ht'
    rw [map_div,map_pow,map_pow,map_pow,out r hr hr']
    change component r z ^ m / component r (P.pairMap (u,w)) ^ m = _
    rw [P.pairMap_away _ _ ht ht',one_pow,div_one]
  have hz : z ^ m ∈ H := H.pow_mem (h.principal ⟨a.val,rfl⟩) m
  have res := H.div_mem hz mem
  change P.pairMap ((u,w)^m) ∈ H
  rw [map_pow]
  rwa [div_div_cancel] at res

theorem RayConditions.cover (h : P.RayConditions V H) :
    (data E).δ.range ⊔ (V.toSubgroup ⊓ (integral E).units) ≤ H ⊔ P.pairMap.range := by
  apply sup_le (h.principal.trans le_sup_left)
  intro x hx
  obtain ⟨u,hu⟩ := localMap_onto P.φ (component P.t x) ⟨hx.2.1 P.t,hx.2.2 P.t⟩
  obtain ⟨w,hw⟩ := localMap_onto ψ (component P.t' x) ⟨hx.2.1 P.t',hx.2.2 P.t'⟩
  apply Subgroup.mem_sup.mpr
  refine ⟨x / P.pairMap (u,w),?_,_,⟨(u,w),rfl⟩,div_mul_cancel _ _⟩
  apply h.level x hx.1
  · rw [map_div,P.pairMap_first,hu,div_self']
  · rw [map_div,P.pairMap_second,hw,div_self']
  intro r _ _ ht ht'
  rw [map_div,P.pairMap_away _ _ ht ht',div_one]

variable (P V)

theorem fixed_index :
    ((data E).δ.range ⊔ (V.toSubgroup ⊓ (integral E).units)).FiniteIndex := by
  let J := (data E).δ.range ⊔ (V.toSubgroup ⊓ (integral E).units)
  have op : IsOpen (J : Set Ad) :=
    J.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset
      ((V.isOpen.inter (open_units E)).mem_nhds ⟨V.one_mem,(integral E).units.one_mem⟩)
      (show V.toSubgroup ⊓ (integral E).units ≤ J from le_sup_right))
  have : DiscreteTopology (Ad ⧸ J) := QuotientGroup.discreteTopology op
  let q := QuotientGroup.mk' J
  have ct : Continuous q := QuotientGroup.continuous_mk
  obtain ⟨K,cp,h⟩ := classes (G := J)
    (fun a _ => (show (data E).δ.range ≤ J from le_sup_left) ⟨a,rfl⟩)
  have surj : q '' K = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective J y
    obtain ⟨a,ha,b,hb,rfl⟩ := h x
    have eq : q a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
    exact ⟨b,hb,by change q b = q (a*b); rw [map_mul,eq]; exact (one_mul (q b)).symm⟩
  have fin := (cp.image ct).finite_of_discrete
  rw [surj] at fin
  have fl : Finite (Ad ⧸ J) := Set.finite_univ_iff.mp fin
  exact ⟨Subgroup.index_ne_zero_of_finite⟩

set_option maxHeartbeats 650000 in
theorem ray_bound (odd : p ≠ 2) (inv : Function.Involutive P.σ) :
    ∃ N : ℕ, ∀ H : Subgroup Ad, P.RayConditions V H → H.index ≤ N := by
  obtain ⟨m,pm,power⟩ := common_power V
  obtain ⟨a,b,u,w,ha,hb,plus,minus⟩ := P.two_generators odd inv (m*(p-1)) (Nat.mul_pos pm (Nat.sub_pos_of_lt hp.out.one_lt))
  obtain ⟨n,bound⟩ := LocalUnits.pair_index odd (u^m) (w^m)
    (by rw [← mul_pow,← pow_mul]; exact plus)
    (by rw [← div_pow,← pow_mul]; exact minus)
  let J := (data E).δ.range ⊔ (V.toSubgroup ⊓ (integral E).units)
  have : J.FiniteIndex := fixed_index V
  refine ⟨n*J.index,fun H h => ?_⟩
  have l : (H.comap P.pairMap).index ≤ n :=
    bound _ (h.opened.preimage P.pairMap_continuous) (h.relation power ha) (h.relation power hb)
  have r : (H ⊔ P.pairMap.range).index ≤ J.index := Subgroup.index_antitone h.cover
  rw [Subgroup.index_comap] at l
  rw [← Subgroup.relIndex_mul_index (show H ≤ H ⊔ P.pairMap.range from le_sup_left),
    Subgroup.relIndex_sup_left]
  exact Nat.mul_le_mul l r

end
end ACSP.TwoLines.SplitPlaces
