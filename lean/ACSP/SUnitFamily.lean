import ACSP.SUnitChoices

/-! # A permutation subgroup of finite index in the augmented S-units -/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Herbrand Finset
open scoped Classical
attribute [local instance] primeAction sumAction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
local notation "W" => InfinitePlace L
local notation "Pr" => HeightOneSpectrum (𝓞 L)
local notation "Z" => Multiplicative ℤ

theorem finite_independent {T : Set Pr} [Fintype T] (u : W → (𝓞 L)ˣ) (z : T → Lˣ)
    (pos : ∀ i : T, 0 < ord i.val (z i)) (away : ∀ (i : T) w, w ≠ i.val → ord w (z i) = 0)
    (m : W → ℤ) (n : T → ℤ)
    (eq : (∏ i, ordinary (u i) ^ m i) * (∏ i, z i ^ n i) = 1) : ∀ i, n i = 0 := by
  intro i
  have h := congrArg i.val.valuationOfNeZero eq
  have unit (j : W) : i.val.valuationOfNeZero (ordinary (u j)) = 1 :=
    (emptyUnits (u j)).property _ (Set.notMem_empty _)
  simp only [map_mul,map_prod,map_zpow,unit,one_zpow,prod_const_one,one_mul,map_one] at h
  rw [prod_eq_single i] at h
  · have e := congrArg Multiplicative.toAdd h
    rw [toAdd_zpow,toAdd_one,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_right (pos i).ne'
  · intro j _ ne
    rw [(ord_eq _ _).mp (away j _ (fun he => ne (Subtype.ext he.symm))),one_zpow]
  · simp

theorem family_independent {T : Set Pr} [Fintype T] (v : W ⊕ T → Augmented T)
    (u : W → (𝓞 L)ˣ) (z : T → Lˣ)
    (small : ∀ i j : W, j ≠ i → Real.log (j (ordinary (u i)).val) < 0)
    (pos : ∀ i : T, 0 < ord i.val (z i)) (away : ∀ (i : T) w, w ≠ i.val → ord w (z i) = 0)
    (left : ∀ i, (v (.inl i)).1.val = ordinary (u i))
    (right : ∀ i, (v (.inr i)).1.val = z i)
    (extra : ∀ i, (v (.inl i)).2 = Multiplicative.ofAdd 1) :
    Function.Injective (evaluate v) := by
  apply (injective_iff_map_eq_one _).mpr
  intro t ht
  let m := fun i => (t (Sum.inl i)).toAdd
  let n := fun i => (t (Sum.inr i)).toAdd
  change (∏ i, v i ^ (t i).toAdd) = 1 at ht
  rw [Fintype.prod_sum_type] at ht
  let f := (sUnits T).subtype.comp (MonoidHom.fst (sUnits T) Z)
  have eq := congrArg f ht
  simp only [map_mul,map_prod,map_zpow,map_one,
    show ∀ i, f (v (.inl i)) = ordinary (u i) from left,
    show ∀ i, f (v (.inr i)) = z i from right] at eq
  have hn := finite_independent u z pos away m n eq
  have vanish (i) : (t (.inr i)).toAdd = 0 := hn i
  simp only [vanish,zpow_zero,prod_const_one,mul_one] at ht eq
  have sum : ∑ i, m i = 0 := by
    have h := congrArg (MonoidHom.snd (sUnits T) Z) ht
    simp only [map_prod,map_zpow,map_one,
      show ∀ i, MonoidHom.snd (sUnits T) Z (v (.inl i)) = Multiplicative.ofAdd 1 from extra] at h
    have r := congrArg Multiplicative.toAdd h
    simpa only [toAdd_prod,toAdd_zpow,smul_eq_mul,mul_one,toAdd_one,
      show (Multiplicative.ofAdd (1 : ℤ)).toAdd = 1 from rfl] using r
  have hm := independent_logs u small m sum eq
  funext x
  apply Multiplicative.toAdd.injective
  cases x with
  | inl i => exact hm i
  | inr i => exact hn i

variable [Algebra F L] (S : Set (HeightOneSpectrum (𝓞 F)))
local notation "G" => L ≃ₐ[F] L
local notation "T" => primesAbove L S

def augmentedAction (g : G) : Augmented (primesAbove L S) →* Augmented (primesAbove L S) :=
  MonoidHom.prodMap (((transport g).comp (sUnits (primesAbove L S)).subtype).codRestrict _
    (sUnit_conjugate g)) (MonoidHom.id _)

theorem family_exists [Fintype (primesAbove L S)] :
    ∃ v : W ⊕ T → Augmented (T), Function.Injective (evaluate v) ∧
      (evaluate v).range.FiniteIndex ∧ ∀ (g : G) x, augmentedAction S g (v x) = v (g • x) := by
  obtain ⟨u,small,hu⟩ := infinite_choices (F := F) (L := L)
  obtain ⟨z,pos,away,hz⟩ := finite_choices (L := L) S
  have mem (i : T) : z i ∈ sUnits (T) :=
    (sUnits_iff _ _).mpr fun w out => away i w (fun e => out (e.symm ▸ i.property))
  let v : W ⊕ T → Augmented (T) :=
    Sum.elim (fun i => ((fromUnit (T) (u i)).1,Multiplicative.ofAdd 1)) (fun i => (⟨z i,mem i⟩,1))
  have inj := family_independent v u z small pos away (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  refine ⟨v,inj,augmented_index (T) v inj,?_⟩
  rintro g (i|i)
  · exact Prod.ext (Subtype.ext (hu g i)) rfl
  exact Prod.ext (Subtype.ext (hz g i)) rfl

end
end ACSP.SquareClasses
