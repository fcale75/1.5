import ACSP.JacquetOrbitSum
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Characters detecting a point of a torus orbit

Every nonidentity element of an abelian group is detected by a
character in an algebraically closed field of characteristic zero.
We will apply this to a quotient by an open stabilizer. -/
namespace ACSP.Picard.OrbitCharacters
noncomputable section
variable {T X : Type} [CommGroup T] (K : Type) [Field K] [IsAlgClosed K] [CharZero K]

theorem separates {x : T} (ne : x ≠ 1) : ∃ χ : T →* Kˣ, χ x ≠ 1 := by
  let H := Subgroup.zpowers x
  let a : H := ⟨x,Subgroup.mem_zpowers x⟩
  have gen (v : H) : v ∈ Subgroup.zpowers a := by
    obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp v.property
    exact Subgroup.mem_zpowers_iff.mpr ⟨n,Subtype.ext hn⟩
  have choose : ∃ u : Kˣ, orderOf u ∣ orderOf a ∧ u ≠ 1 := by
    by_cases z : orderOf a = 0
    · exact ⟨-1,by rw [z]; exact dvd_zero _,fun h =>
        (show (-1 : K) ≠ 1 by norm_num) (congrArg Units.val h)⟩
    have : NeZero ((orderOf a : ℕ) : K) := ⟨Nat.cast_ne_zero.mpr z⟩
    obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K (orderOf a)
    let u := (hζ.isUnit z).unit
    have prim : IsPrimitiveRoot u (orderOf a) := IsPrimitiveRoot.coe_units_iff.mp hζ
    refine ⟨u,prim.eq_orderOf.symm.dvd,fun e => ?_⟩
    have h : a = 1 := orderOf_eq_one_iff.mp (prim.eq_orderOf.trans (orderOf_eq_one_iff.mpr e))
    exact ne (congrArg Subtype.val h)
  obtain ⟨u,ord,nz⟩ := choose
  let f := monoidHomOfForallMemZpowers gen ord
  let i := H.subtype.toAdditive.toIntLinearMap
  have inj : Function.Injective i := fun _ _ e =>
    Additive.toMul.injective (Subtype.ext (congrArg Additive.toMul e))
  have := divisible_units K
  obtain ⟨b,hb⟩ := Module.Injective.out i inj f.toAdditive.toIntLinearMap
  let χ : T →* Kˣ := b.toAddMonoidHom.toMultiplicative
  have eq : χ x = f a := congrArg Additive.toMul (hb (Additive.ofMul a))
  exact ⟨χ,by rw [eq,show f a = u from monoidHomOfForallMemZpowers_apply_gen gen ord]; exact nz⟩

variable [MulAction T X]

omit [IsAlgClosed K] [CharZero K] in
theorem on_orbit (x : X) (χ : T →* Kˣ) (triv : MulAction.stabilizer T x ≤ χ.ker) :
    ∃ f : X → K, f x = 1 ∧ (∀ y, y ∉ MulAction.orbit T x → f y = 0) ∧
      ∀ a y, f (a • y) = (χ a).val * f y := by
  classical
  let f (y : X) : K := if h : ∃ a : T, a • x = y then (χ h.choose).val else 0
  have ev (a : T) : f (a • x) = (χ a).val := by
    have h : ∃ b : T, b • x = a • x := ⟨a,rfl⟩
    rw [show f (a • x) = (χ h.choose).val from dite_eq_left h]
    have e : a⁻¹ * h.choose ∈ MulAction.stabilizer T x := by
      rw [MulAction.mem_stabilizer_iff,mul_smul,h.choose_spec,inv_smul_smul]
    have z := MonoidHom.mem_ker.mp (triv e)
    rw [map_mul,map_inv,inv_mul_eq_one] at z
    rw [z]
  have away (y : X) (hy : y ∉ MulAction.orbit T x) : f y = 0 := dite_eq_right hy
  refine ⟨f,by simpa using ev 1,away,fun a y => ?_⟩
  by_cases h : y ∈ MulAction.orbit T x
  · obtain ⟨b,rfl⟩ := h
    rw [← mul_smul,ev,ev,map_mul,Units.val_mul]
  rw [away y h,mul_zero]
  apply away
  rintro ⟨b,hb⟩
  dsimp only at hb
  exact h ⟨a⁻¹*b,by dsimp only; rw [mul_smul,hb,inv_smul_smul]⟩

theorem separate_points (T : Type) [CommGroup T] [MulAction T X]
    (x y : X) (ne : y ≠ x) :
    ∃ (χ : T →* Kˣ) (f : X → K), f x ≠ f y ∧ ∀ a z, f (a • z) = (χ a).val * f z := by
  by_cases h : y ∈ MulAction.orbit T x
  · obtain ⟨a,rfl⟩ := h
    let S := MulAction.stabilizer T x
    have nz : QuotientGroup.mk' S a ≠ 1 :=
      fun e => ne (MulAction.mem_stabilizer_iff.mp ((QuotientGroup.eq_one_iff a).mp e))
    obtain ⟨ψ,hψ⟩ := separates K nz
    let χ := ψ.comp (QuotientGroup.mk' S)
    obtain ⟨f,hf,_,act⟩ := on_orbit K x χ (fun t ht => MonoidHom.mem_ker.mpr (by
      change ψ (QuotientGroup.mk' S t) = 1
      rw [show QuotientGroup.mk' S t = 1 from (QuotientGroup.eq_one_iff t).mpr ht,map_one]))
    refine ⟨χ,f,?_,act⟩
    rw [act,hf,mul_one]
    exact fun e => hψ (Units.ext e.symm)
  obtain ⟨f,hf,hz,act⟩ := on_orbit K x (1 : T →* Kˣ) (by simp)
  exact ⟨1,f,by rw [hf,hz y h]; exact one_ne_zero,act⟩

end
end ACSP.Picard.OrbitCharacters
