import ACSP.IndependentSigns
import ACSP.InertParameter
import ACSP.ImageDensity

/-!
# The density input for choosing the quaternion

A product of the quadratic characters is trivial only if the
product of the radicands is a square. Apply the finite quotient
Chebotarev bound to the identity in their joint image.
-/
namespace ACSP.TwoLines
open Filter
noncomputable section

variable {F Ω I Q : Type} [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
    {a : I → Fˣ} {χ : I → Quadratic Gal(Ω/F)}
    {L : Finset I} {C : Counting Q} {frob : Q → Gal(Ω/F)}

omit [IsGalois F Ω] in
theorem RootCharacter.action {ε : Quadratic Gal(Ω/F)} {b : Fˣ}
    (h : RootCharacter ε b) : ∃ x : Ω, x^2 = algebraMap F Ω b.val ∧
      ∀ g : Gal(Ω/F), g x = (weight (ε g) : Ω) * x := by
  obtain ⟨x,sq,act⟩ := h
  refine ⟨x,sq,fun g => ?_⟩
  by_cases e : ε g = 1
  · rw [e,map_one,Int.cast_one,one_mul]
    exact (act g).mp e
  have neq := mt (act g).mpr e
  rw [weight_neg e,Int.cast_neg,Int.cast_one,neg_one_mul]
  exact (eq_or_eq_neg_of_sq_eq_sq _ _ (show (g x)^2 = x^2 by
    rw [← map_pow,sq,g.commutes])).resolve_left neq

theorem independent_action (h : ∀ i, RootCharacter (χ i) (a i))
    (ind : ACSP.Quadratic.Independent a L) (S : Finset I) (hs : S ⊆ L) (ne : S.Nonempty) :
    ∃ g, ∏ i ∈ S, χ i g ≠ 1 := by
  by_contra! all
  choose x sq act using fun i => (h i).action
  have inv : ∏ i ∈ S, x i ∈ Set.range (algebraMap F Ω) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro g
    have eq := congrArg (fun u => (weight u : Ω)) (all g)
    simp only [map_prod,Int.cast_prod,map_one,Int.cast_one] at eq
    rw [map_prod]
    simp only [act,Finset.prod_mul_distrib,eq,one_mul]
  obtain ⟨b,hb⟩ := inv
  have e : b^2 = (∏ i ∈ S, a i).val := by
    apply (algebraMap F Ω).injective
    rw [map_pow,hb,← Finset.prod_pow,Units.coe_prod,map_prod]
    exact Finset.prod_congr rfl fun i _ => sq i
  have nz : b ≠ 0 := by
    intro z
    rw [z,zero_pow (by decide : 2 ≠ 0)] at e
    exact Units.ne_zero _ e.symm
  exact ind S hs ne ((isSquare_iff_exists_sq _).mpr ⟨Units.mk0 b nz,Units.ext e.symm⟩)

theorem split_bound (ch : C.Chebotarev frob) (root : ∀ i, RootCharacter (χ i) (a i))
    (lc : ∀ i, IsLocallyConstant (χ i)) (ind : ACSP.Quadratic.Independent a L)
    (η : ℝ) (pos : 0 < η) : ∀ᶠ n in atTop,
      C.count n {q | ∀ i ∈ L, χ i (frob q) = 1} ≤ ((1/2 : ℝ)^L.card + η) * C.total n := by
  obtain ⟨H,grp,fin,p,onto,sm,card,ker⟩ := joint_quotient χ lc L (independent_action root ind)
  have stable : ∀ x y : H, IsConj x y → x ∈ ({1} : Set H) → y ∈ ({1} : Set H) := by
    intro x y c e
    obtain ⟨g,rfl⟩ := isConj_iff.mp c
    simp [show x = 1 from e]
  have bd : (Nat.card ({1} : Set H) : ℝ) < ((1/2 : ℝ)^L.card + η) * Nat.card H := by
    rw [Nat.card_unique,card,Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,add_mul,
      ← mul_pow,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_pow]
    exact lt_add_of_pos_right _ (by positivity)
  have eq : {q | ∀ i ∈ L, χ i (frob q) = 1} = {q | p (frob q) ∈ ({1} : Set H)} :=
    Set.ext fun q => (ker (frob q)).symm
  rw [eq]
  exact ch p onto sm _ stable _ bd

structure Signs (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] where
  χ : Fˣ → Quadratic Gal(Ω/F)
  root : ∀ b, RootCharacter (χ b) b
  lc : ∀ b, IsLocallyConstant (χ b)

def signs (F Ω : Type) [Field F] [Field Ω] [Algebra F Ω] [IsGalois F Ω] [IsAlgClosed Ω] :
    Signs F Ω :=
  ⟨fun b => (sign_of_square (Ω := Ω) b).choose,
    fun b => (sign_of_square (Ω := Ω) b).choose_spec.1,
    fun b => (sign_of_square (Ω := Ω) b).choose_spec.2⟩

def Signs.inert (H : Signs F Ω) (frob : Q → Gal(Ω/F)) (a : Fˣ) : Set Q :=
  {q | H.χ a (frob q) ≠ 1}

theorem Signs.chebotarev (H : Signs F Ω) (ch : C.Chebotarev frob)
    (b : I → Fˣ) (L : Finset I) (ind : ACSP.Quadratic.Independent b L)
    (η : ℝ) (pos : 0 < η) : ∀ᶠ n in atTop,
      C.count n {q | ∀ i ∈ L, q ∉ H.inert frob (b i)} ≤
        ((1/2 : ℝ)^L.card + η) * C.total n := by
  simpa only [inert,Set.mem_ofPred_eq,not_not] using
    split_bound ch (fun i => H.root (b i)) (fun i => H.lc (b i)) ind η pos

end
end ACSP.TwoLines
