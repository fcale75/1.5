import ACSP.LocalSquareTests

/-! # Separating representatives of the narrow quotient together with S-unit classes -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum SquareClasses FiniteIdeles Filter Hecke
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "Kᵥ" v:max => HeightOneSpectrum.adicCompletion F v
local notation "ιᵥ" v:max => algebraMap F (HeightOneSpectrum.adicCompletion F v)
variable {S : Set (HeightOneSpectrum (𝓞 F))}

open TwoLines

def adjust (S : Set Pl) (x : Ad) (a : Fˣ) (u : sUnits S) :=
  signsAt S (a*u.val) (x / (data F).δ (a*u.val))

theorem adjust_away {x : Ad} {a : Fˣ}
    (ha : ∀ v ∉ S, val v ((data F).δ a) = val v x) (u : sUnits S) {v : Pl} (hv : v ∉ S) :
    val v (x / (data F).δ (a*u.val)) = 1 := by
  have h : val v ((data F).δ u.val) = 1 := (agrees v u.val).trans (u.property v hv)
  rw [map_div,map_mul,map_mul,h,mul_one,ha v hv,div_self']

theorem adjust_same_class {x y : Ad} {a b : Fˣ} {u w : sUnits S}
    (ha : ∀ v ∉ S, val v ((data F).δ a) = val v x)
    (hb : ∀ v ∉ S, val v ((data F).δ b) = val v y)
    (e : adjust S x a u = adjust S y b w) :
    QuotientGroup.mk' (narrowSquares S) x = QuotientGroup.mk' (narrowSquares S) y := by
  obtain ⟨pos,sq⟩ := signsAt_equal e
  apply div_eq_one.mp
  refine (map_div (QuotientGroup.mk' (narrowSquares S)) x y).symm.trans ?_
  apply (QuotientGroup.eq_one_iff _).mpr
  apply Subgroup.mem_sup.mpr
  refine ⟨_,⟨_,pos,rfl⟩,(x / (data F).δ (a*u.val)) / (y / (data F).δ (b*w.val)),?_,?_⟩
  · constructor
    · intro v hv
      rw [map_zero,zero_binary]
      exact sq v hv
    intro v hv
    rw [map_div,adjust_away ha u hv,adjust_away hb w hv,div_one]
  rw [map_div,div_div_div_comm x,mul_div_cancel]

theorem adjust_separates (tests : SquareTests localization S)
    {x : Ad} {a : Fˣ} {u w : sUnits S} (e : adjust S x a u = adjust S x a w) :
    unitClass S u = unitClass S w := by
  apply div_eq_one.mp
  refine (map_div (unitClass S) u w).symm.trans ?_
  apply unit_test tests
  intro v hv
  have h := (signsAt_equal e.symm).2 v hv
  have same : (x / (data F).δ (a*w.val)) / (x / (data F).δ (a*u.val)) =
      (data F).δ (u/w).val := by
    rw [Subgroup.coe_div,map_div,map_mul,map_mul]
    rw [div_div_div_comm x,div_self',one_div,inv_div,mul_div_mul_comm,div_self',one_mul]
  rw [same] at h
  exact h

theorem narrow_injection (pr : PrincipalAway S) (tests : SquareTests localization S) :
    Nonempty ((NarrowClasses S × SUnitClasses S) ↪ LocalSigns S) := by
  choose x hx using QuotientGroup.mk'_surjective (narrowSquares S)
  choose a ha using fun z => principal_adjust pr (x z)
  choose u hu using (show ∀ i : SUnitClasses S, ∃ w : sUnits S, unitClass S w = i from
    QuotientGroup.mk'_surjective _)
  refine ⟨⟨fun z => adjust S (x z.1) (a z.1) (u z.2),?_⟩⟩
  rintro ⟨z,i⟩ ⟨w,j⟩ eq
  have e := adjust_same_class (ha z) (ha w) eq
  rw [hx,hx] at e
  subst w
  have g := adjust_separates tests (x := x z) (a := a z) (u := u i) (w := u j) eq
  rw [hu,hu] at g
  exact Prod.ext rfl g

end
end ACSP.QuadraticForms
