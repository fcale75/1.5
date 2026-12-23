import ACSP.AbelianIsogenyQuotient
import ACSP.ProductFlatEpi

/-! # Descent through an étale map whose fibres are orbits

Orbit transitivity need only be checked on rational points over the
algebraically closed base. Multiplication will use the product action.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj LocalFrameMap
noncomputable section
variable {k : Type} [Field k] {X Y Z : Over (Spec (CommRingCat.of k))}
local notation "S" => Spec (CommRingCat.of k)
local notation "pt" => Over.mk (𝟙 S)
set_option maxHeartbeats 1800000

variable {G : Type} [Group G] {f : Y ⟶ X} {d : G → (Y ⟶ Y)}

structure OrbitMap (f : Y ⟶ X) (d : G → (Y ⟶ Y)) : Prop where
  one : d 1 = 𝟙 Y
  comp : ∀ g h, d (g*h) = d g ≫ d h
  over : ∀ g, d g ≫ f = f
  fiber : ∀ a b : pt ⟶ Y, a ≫ f = b ≫ f → ∃ g, a ≫ d g = b

theorem OrbitMap.square (A : OrbitMap f d) :
    OrbitMap (f ⊗ₘ f) (fun g : G × G => d g.1 ⊗ₘ d g.2) := by
  constructor
  · change d 1 ⊗ₘ d 1 = _
    simp [A.one]
  · intro g h
    simp only [Prod.fst_mul,Prod.snd_mul,A.comp,tensorHom_comp_tensorHom]
  · intro g
    rw [tensorHom_comp_tensorHom,A.over,A.over]
  · intro a b e
    have u := congrArg (fun z => z ≫ fst X X) e
    have v := congrArg (fun z => z ≫ snd X X) e
    simp only [Category.assoc,tensorHom_fst,tensorHom_snd] at u v
    obtain ⟨g,hg⟩ := A.fiber (a ≫ fst Y Y) (b ≫ fst Y Y) (by simpa only [Category.assoc] using u)
    obtain ⟨h,hh⟩ := A.fiber (a ≫ snd Y Y) (b ≫ snd Y Y) (by simpa only [Category.assoc] using v)
    refine ⟨(g,h),?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc,tensorHom_fst,← Category.assoc]
      exact hg
    · rw [Category.assoc,tensorHom_snd,← Category.assoc]
      exact hh

theorem OrbitMap.descend [IsAlgClosed k] [IsProper Y.hom] [IsProper X.hom]
    [Etale f.left] [Surjective f.left] (A : OrbitMap f d)
    (u : Y ⟶ Z) (h : ∀ g, d g ≫ u = u) : ∃ v : X ⟶ Z, f ≫ v = u := by
  have := over_proper f
  let t (g : G) := (d g).left
  have over (g : G) : t g ≫ f.left = f.left := congrArg Over.Hom.left (A.over g)
  have tr (x y : S ⟶ Y.left) (hx : x ≫ f.left ≫ X.hom = 𝟙 S) (e : x ≫ f.left = y ≫ f.left) :
      ∃ g, x ≫ t g = y := by
    have hy := hx
    rw [← Category.assoc,e,Category.assoc,Over.w] at hy
    rw [Over.w] at hx
    let a : pt ⟶ Y := Over.homMk x hx
    let b : pt ⟶ Y := Over.homMk y hy
    obtain ⟨g,hg⟩ := A.fiber a b (by ext1; exact e)
    exact ⟨g,congrArg Over.Hom.left hg⟩
  let T : Translations f.left G := ⟨t,over,congrArg Over.Hom.left A.one,
    fun g h => congrArg Over.Hom.left (A.comp g h),
    fun x y e => geometric_transitivity X.hom t over tr x y e⟩
  obtain ⟨v,hv⟩ := T.descends u.left (fun g => congrArg Over.Hom.left (h g))
  have base : v ≫ Z.hom = X.hom := by
    apply (cancel_epi f.left).mp
    rw [← Category.assoc,hv,Over.w,Over.w]
  refine ⟨Over.homMk v base,?_⟩
  ext1
  exact hv

end
end ACSP.Inversion.ProjectivePair.Cech
