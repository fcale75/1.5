import ACSP.QuadraticArtin

/-! # Quadratic characters with values in the 2-adic coefficient field -/
namespace ACSP.QuadraticForms
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum FiniteIdeles Hecke TwoLines
open scoped NumberField.AdeleRing Classical
variable {F : Type} [Field F] [NumberField F]
local notation "Pl" => HeightOneSpectrum (𝓞 F)
local notation "Ad" => 𝔸ᶠ[F]ˣ
local notation "K₂" => PadicAlgCl 2
local notation "Primes" => arithmeticPrimes F
variable {χ : 𝔸ᶠ[F]ˣ →* (PadicAlgCl 2)ˣ}

def ArtinValues (χ : Ad →* K₂ˣ) : Prop :=
  ∃ η : Galois F →* K₂ˣ, IsLocallyConstant η ∧
    ∀ w : Pl, (∀ z, Supported w z → z ∈ (integral F).units → χ z = 1) →
      (Primes).inertiaGroup w ≤ η.ker ∧ ∀ z, Uniformizer w z → η ((Primes).frob w) = χ z

def signIn (K : Type) [Field K] : C2 →* Kˣ :=
  ((Int.castRingHom K).toMonoidHom.comp weight).toHomUnits

theorem sign_factor {G K : Type} [Group G] [TopologicalSpace G] [Field K] (f : G →* Kˣ)
    (lc : IsLocallyConstant f) (h : ∀ x, f x ^ 2 = 1) :
    ∃ ε : G →* C2, IsLocallyConstant ε ∧ (∀ x, ε x = 1 ↔ f x = 1) ∧
      ∀ x, signIn K (ε x) = f x := by
  let s := Multiplicative.ofAdd (1 : ZMod 2)
  have ne : s ≠ 1 := one_ne_zero (α := ZMod 2)
  have neg (x : G) (hx : f x ≠ 1) : (f x).val = -1 :=
    (sq_eq_one_iff.mp (show (f x).val ^ 2 = 1 from congrArg Units.val (h x))).resolve_left
      (fun e => hx (Units.ext e))
  let b := fun u : Kˣ => if u = 1 then (1:C2) else s
  let ε : G →* C2 :=
    { toFun := b ∘ f
      map_one' := by simp [b]
      map_mul' := fun x y => by
        simp only [Function.comp_apply,map_mul]
        by_cases hx : f x = 1
        · simp [b,hx]
        by_cases hy : f y = 1
        · simp [b,hy]
        have eq : f x * f y = 1 := Units.ext (by rw [Units.val_mul,neg x hx,neg y hy]; simp)
        simp only [b,eq,ite_eq_left rfl,ite_eq_right hx,ite_eq_right hy,quadratic_mul ne ne] }
  refine ⟨ε,lc.comp b,fun x => ?_,fun x => ?_⟩
  · change b (f x) = 1 ↔ _
    simp [b,ne]
  by_cases e : f x = 1
  · rw [show ε x = 1 from ite_eq_left e,map_one,e]
  apply Units.ext
  change (weight (b (f x)) : K) = _
  rw [show b (f x) = s from ite_eq_right e,weight_neg ne,neg x e]
  simp

theorem artin_quadratic (lc : IsLocallyConstant χ)
    (pos : ∀ a ∈ positiveElements F, χ ((data F).δ a) = 1) (h : ∀ z, χ z ^ 2 = 1) :
    ArtinValues χ := by
  obtain ⟨ε,le,one,eq⟩ := sign_factor χ lc h
  obtain ⟨η,lη,units,frob⟩ := quadratic_artin (P := arithmeticPrimes F)
    (Progression.primes_arithmetic prime_progressions) ε le (fun a ha => (one _).mpr (pos a ha))
  refine ⟨(signIn _).comp η,lη.comp (signIn _),?_⟩
  intro w un
  have t : ∀ z, Supported w z → z ∈ (integral F).units → ε z = 1 :=
    fun z hz hu => (one z).mpr (un z hz hu)
  constructor
  · intro g hg
    obtain ⟨z,hz,e⟩ := (show η g ∈ ε '' {z | Supported w z ∧ z ∈ (integral F).units} by
      rw [← units]; exact ⟨g,hg,rfl⟩)
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,← e,t z hz.1 hz.2,map_one]
  intro z hz
  obtain ⟨x,hx,e⟩ := frob w
  have r := hx.ratio hz
  have he := t _ r.1 r.2
  rw [map_mul,map_inv,mul_inv_eq_one] at he
  rw [MonoidHom.comp_apply,e,he,eq]

end
end ACSP.QuadraticForms
