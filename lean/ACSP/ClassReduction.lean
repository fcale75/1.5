import ACSP.ClassNeighbors

/-!
# Coefficient changes on quaternionic class functions

Lift a residue-field function by choosing a lift of each value. No
choice of lift has to preserve sums. Reduction itself intertwines
the neighbor and translation operators.
-/
namespace ACSP.ClassSet
open DoubleCoset
noncomputable section
variable {A R K k : Type*} [Group A] [CommRing R] [CommRing K] [Field k]
    {Γ U : Subgroup A} {S : Finset A} {a : A}

def coefficients {C : Type*} (ι : R →+* K) : (C → R) →ₛₗ[ι] C → K where
  toFun f c := ι (f c)
  map_add' := by intro f g; ext c; simp
  map_smul' := by intro r f; ext c; simp

def reduce (σ : R →+* k) (Γ U : Subgroup A) : (Classes Γ U → R) →ₛₗ[σ] A → k where
  toFun f a := σ (f (mk Γ U a))
  map_add' := by intro f g; ext a; simp
  map_smul' := by intro r f; ext a; simp

theorem lift (σ : R →+* k) (surj : Function.Surjective σ) (x : A → k)
    (inv : ∀ γ ∈ Γ, ∀ w ∈ U, ∀ z, x (γ*z*w) = x z) :
    ∃ v, reduce σ Γ U v = x := by
  choose y hy using surj
  refine ⟨fun c => y (x c.out),?_⟩
  funext z
  change σ (y (x (mk Γ U z).out)) = x z
  obtain ⟨γ,hγ,w,hw,e⟩ := mk_out_eq_mul Γ U z
  rw [hy,e,inv γ hγ w hw]

theorem reduce_hecke (σ : R →+* k) (h : Representatives U S) (v : Classes Γ U → R) :
    reduce σ Γ U (hecke R Γ U S v) = neighbors k S (reduce σ Γ U v) := by
  funext x
  change σ (hecke R Γ U S v (mk Γ U x)) = ∑ d ∈ S, σ (v (mk Γ U (x*d)))
  rw [hecke_apply h,map_sum]

theorem reduce_translate (σ : R →+* k) (ha : a ∈ Subgroup.normalizer (U : Set A))
    (v : Classes Γ U → R) :
    reduce σ Γ U (translate R Γ U a v) = right k a (reduce σ Γ U v) := by
  funext x
  change σ (translate R Γ U a v (mk Γ U x)) = σ (v (mk Γ U (x*a)))
  rw [translate_apply ha]

theorem coefficients_hecke (ι : R →+* K) (S : Finset A) (v : Classes Γ U → R) :
    coefficients ι (hecke R Γ U S v) = hecke K Γ U S (coefficients ι v) := by
  funext c
  exact map_sum ι _ _

theorem coefficients_translate (ι : R →+* K) (a : A) (v : Classes Γ U → R) :
    coefficients ι (translate R Γ U a v) = translate K Γ U a (coefficients ι v) := rfl

theorem commute_class (h : Representatives U S) (ha : a ∈ Subgroup.normalizer (U : Set A))
    (apart : ∀ d ∈ S, d*a = a*d) (v : Classes Γ U → R) :
    hecke R Γ U S (translate R Γ U a v) = translate R Γ U a (hecke R Γ U S v) := by
  funext c
  rw [← out_eq' c,hecke_apply h,translate_apply ha,hecke_apply h]
  exact Finset.sum_congr rfl fun d hd => by rw [translate_apply ha,mul_assoc,apart d hd,mul_assoc]

end
end ACSP.ClassSet
