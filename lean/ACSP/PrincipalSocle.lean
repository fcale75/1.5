import ACSP.PrincipalLowerContraction

/-! # Existence of an irreducible subrepresentation

A single compact open level sees every nonzero submodule. Indeed,
move a nonzero value to the identity and contract the lower triangular
part of the level before averaging. Admissibility then lets us choose
a submodule with minimal dimension of fixed vectors.
-/
namespace ACSP.Picard.Principal
open ClassSet Weil Generation
noncomputable section
variable {G k V : Type} [Group G] [Field k] [AddCommGroup V] [Module k V]

theorem simple_of_fixed [Nontrivial V] (ρ : G →* V ≃ₗ[k] V) (J : Subgroup G)
    (fin : FiniteDimensional k (fixedSpace ρ J))
    (detect : ∀ W, Stable ρ W → W ≠ ⊥ → ∃ x ∈ W, x ∈ fixedSpace ρ J ∧ x ≠ 0) :
    ∃ W : Submodule k V, ∃ st : Stable ρ W, W ≠ ⊥ ∧
      ∀ U, Stable (Shear.restrict ρ W st) U → U ≠ ⊥ → U = ⊤ := by
  classical
  let R := fixedSpace ρ J
  have someDim : ∃ n : ℕ, ∃ W, Stable ρ W ∧ W ≠ ⊥ ∧ Module.finrank k ↥(W ⊓ R) = n :=
    ⟨_,⊤,fun _ _ _ => trivial,top_ne_bot,rfl⟩
  obtain ⟨W,hw,nw,dim⟩ := Nat.find_spec someDim
  obtain ⟨x,hx,fix,nx⟩ := detect W hw nw
  let D := cyclic ρ x
  have st : Stable ρ D := orbit_stable ρ x
  have hD : D ≤ W := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact hw _ _ hx)
  have gen : x ∈ D := (generator ρ x).property
  refine ⟨D,st,fun h => nx (show x = 0 from (h ▸ gen : x ∈ (⊥ : Submodule k V))),?_⟩
  intro U hu nu
  let T := U.map D.subtype
  have sub : T ≤ D := by rintro _ ⟨y,_,rfl⟩; exact y.property
  have live : T ≠ ⊥ := by
    intro zero
    apply nu
    exact Submodule.map_injective_of_injective D.subtype_injective
      (zero.trans (Submodule.map_bot _).symm)
  have ht : Stable ρ T := by
    rintro g _ ⟨v,hv,rfl⟩
    exact ⟨_,hu g v hv,rfl⟩
  have fd : FiniteDimensional k ↥(W ⊓ R) := Submodule.finiteDimensional_of_le inf_le_right
  have eq : T ⊓ R = W ⊓ R := Submodule.eq_of_le_of_finrank_le
    (inf_le_inf_right _ (sub.trans hD)) (dim.le.trans (Nat.find_min' someDim ⟨T,ht,live,rfl⟩))
  have xt : x ∈ T := (show x ∈ T ⊓ R from eq.symm ▸ (show x ∈ W ⊓ R from ⟨hx,fix⟩)).1
  have le : D ≤ T := Submodule.span_le.mpr (by rintro _ ⟨g,rfl⟩; exact ht _ _ xt)
  apply top_unique
  intro v _
  obtain ⟨w,hw,e⟩ := le v.property
  exact (show w = v from Subtype.ext e) ▸ hw

end
end ACSP.Picard.Principal

namespace ACSP.Picard.Sim.Gauss
open Principal ClassSet Weil
noncomputable section
variable {t : ℕ} [Fact t.Prime] {I k : Type} [Field k] [Fintype I]
    {χ : Torus ℚ_[t] I →* kˣ} (tk : (t:k) ≠ 0)
local notation "F" => ℚ_[t]
local notation "G" => GroupAt ℚ_[t] I
local notation "V" => space (upper ℚ_[t] I) diag χ
local notation "A" => series (upper ℚ_[t] I) diag χ

omit [Fintype I] in
theorem contract_value {q : ℕ} (triv : ∀ d, diag d ∈ fullLevel t I q → χ d = 1)
    (f : V) (n : ℕ) (fix : ∀ g ∈ fullLevel t I n, (A) g f = f)
    (g : G) (hg : g ∈ fullLevel t I q) :
    f.val (g * diag (shrink t I n)⁻¹) = f.val (diag (shrink t I n)⁻¹) := by
  obtain ⟨u,hu,d,hd,h,hh,eq,one,unit,tri⟩ := lower_part hg
  let a := shrink t I n
  let y := diag a * h * (diag a)⁻¹
  have fac : g * diag a⁻¹ = u * diag (d*a⁻¹) * y := by
    rw [eq,map_mul,map_inv]
    unfold y
    group
  have f1 := congrFun (congrArg Subtype.val (fix _ (contract_lower hh one unit tri n))) 1
  change f.val (1*y) = f.val 1 at f1
  rw [one_mul] at f1
  change f.val (g * diag a⁻¹) = f.val (diag a⁻¹)
  rw [fac,f.property.2 u hu,map_mul,triv d hd,one_mul,f1]
  simpa only [one_mul,mul_one] using (f.property.2 1 (upper F I).one_mem a⁻¹ 1).symm

include tk in
theorem fixed_in_submodule [Nontrivial (V)] :
    ∃ q, ∀ W, Stable (A) W → W ≠ ⊥ →
      ∃ x ∈ W, x ∈ fixedSpace (A) (fullLevel t I q) ∧ x ≠ 0 := by
  obtain ⟨f,one⟩ := normalized_test (χ := χ)
  obtain ⟨q,hq⟩ := Ball.has_level (A) (Principal.smooth _ _ _) f
  have triv (d) (hd : diag d ∈ fullLevel t I q) : χ d = 1 := by
    have e := congrFun (congrArg Subtype.val (hq _ hd)) 1
    change f.val (1*diag d) = f.val 1 at e
    have h := f.property.2 1 (upper F I).one_mem d 1
    rw [one_mul,mul_one,one,mul_one] at h
    rw [one_mul,one,h] at e
    exact Units.ext e
  refine ⟨q,fun W st nw => ?_⟩
  obtain ⟨w,hw,nw⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nw
  have existsG : ∃ g, w.val g ≠ 0 := by
    by_contra! bad
    exact nw (Subtype.ext (funext bad))
  obtain ⟨g,ng⟩ := existsG
  let v := (A) g w
  have live : v.val 1 ≠ 0 := by
    change w.val (1*g) ≠ 0
    rwa [one_mul]
  obtain ⟨n,hn⟩ := Ball.has_level (A) (Principal.smooth _ _ _) v
  let a := (shrink t I n)⁻¹
  let x : W := ⟨(A) (diag a) v,st _ _ (st _ _ hw)⟩
  let p := ((LinearMap.proj (1:G)).comp (space (upper F I) diag χ).subtype).comp W.subtype
  have nz : p x ≠ 0 := by
    change v.val (1 * diag a) ≠ 0
    rw [← mul_one (1 * diag a),v.property.2 _ (upper F I).one_mem]
    exact mul_ne_zero (χ a).ne_zero live
  let ρ : G →* W ≃ₗ[k] W := Shear.restrict (A) W st
  have sm : Smooth («V» := W) (k := k) ρ := by
    intro z
    rw [IsLocallyConstant.iff_eventually_eq]
    intro h
    filter_upwards [(Principal.smooth _ _ _ z.val).eventually_eq h] with b hb
    exact Subtype.ext hb
  have law (h) (hh : h ∈ fullLevel t I q) : p (ρ h x) = p x := by
    change v.val (1*h*diag a) = v.val (1*diag a)
    rw [one_mul,one_mul]
    exact contract_value triv v n hn h hh
  obtain ⟨y,hy,fix⟩ := lift_full tk q sm p x law
  refine ⟨y.val,y.property,fun h hh => congrArg Subtype.val (fix h hh),fun e => nz ?_⟩
  have z : y = 0 := Subtype.ext e
  rw [← hy,z,map_zero]

include tk in
theorem principal_socle [Nontrivial (V)] :
    ∃ W : Submodule k (V), ∃ st : Stable (A) W, W ≠ ⊥ ∧
      ∀ U, Stable (Y := W) (k := k) (Shear.restrict (A) W st) U → U ≠ ⊥ → U = ⊤ := by
  obtain ⟨q,detect⟩ := fixed_in_submodule (χ := χ) tk
  let J : OpenSubgroup (G) := ⟨fullLevel t I q,full_open q⟩
  have cp : IsCompact (J : Set (G)) := isCompact_iff_compactSpace.mpr (full_compact q)
  have ad := Principal.admissible (upper F I) diag χ (data t I 0).compact (data t I 0).iw
  exact simple_of_fixed (A) (fullLevel t I q) (ad J cp) detect

end
end ACSP.Picard.Sim.Gauss
