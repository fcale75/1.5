import ACSP.PairedProduct

/-!
# Nonvanishing by translation at a spare split place

Choose the first translate so that evaluation on the first image
is nonzero. This determines a nonzero vector in the second space.
Move its image independently to make its value at one nonzero.
-/
namespace ACSP.Balls
open ClassSet Module
noncomputable section
variable {T K G k : Type} [Group T] [Group K] [Group G] [Field k]
    {j : K →* T} {i : G →* T} {W Z : Submodule k (T → k)}

theorem SimpleSpace.injective (H : SimpleSpace (action k j) W) {A : W →ₗ[k] T → k}
    (ha : ∀ g y, A (H.act g y) = right k (j g) (A y)) (ne : A ≠ 0) :
    Function.Injective A := by
  have irr := H.simple_rep (p := MonoidHom.id K) H.act (fun _ _ => rfl)
  let U : Subrepresentation (asRep H.act) := {
    toSubmodule := A.ker
    apply_mem_toSubmodule := by
      intro g y hy
      change A (H.act g y) = 0
      rw [ha,show A y = 0 from hy,map_zero] }
  rcases IsSimpleOrder.eq_bot_or_eq_top U with h|h
  · exact LinearMap.ker_eq_bot.mp (congrArg Subrepresentation.toSubmodule h)
  · exact (ne (LinearMap.ker_eq_top.mp (congrArg Subrepresentation.toSubmodule h))).elim

def moveBy (A : W →ₗ[k] T → k) (t : T) := (right k t).toLinearMap.comp A

theorem moveBy_commute {A : W →ₗ[k] T → k} {r : K →* W ≃ₗ[k] W}
    (ha : ∀ g y, A (r g y) = right k (j g) (A y))
    {t : T} (comm : ∀ g, Commute (j g) t) (g : K) (y : W) :
    moveBy A t (r g y) = right k (j g) (moveBy A t y) := by
  funext x
  change A (r g y) (x*t) = A y (x*j g*t)
  rw [ha]
  change A y (x*t*j g) = _
  rw [mul_assoc,← (comm g).eq,← mul_assoc]

variable [TopologicalSpace T] {Δ : Subgroup T}

theorem nonzero_at_place (strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g})
    {b : T → k} (hb : b ∈ functions k Δ) (ne : b ≠ 0) : ∃ g, b (i g) ≠ 0 := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp ne
  obtain ⟨_,hz,δ,hδ,g,rfl⟩ := strong.inter_open_nonempty _
    (hb.1.isOpen_fiber (b t)) ⟨t,rfl⟩
  refine ⟨g,?_⟩
  rw [← hb.2 δ hδ,show b (δ*i g) = b t from hz]
  exact ht

theorem product_nonzero (d : Dual k W ≃ₗ[k] Z)
    (strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g})
    {A : W →ₗ[k] T → k} {B : Z →ₗ[k] T → k}
    (ha : ∀ y, A y ∈ functions k Δ) (hb : ∀ y, B y ∈ functions k Δ)
    (ne : A ≠ 0) (inj : Function.Injective B) :
    ∃ g h, product d (moveBy A (i g)) (moveBy B (i h)) 1 ≠ 0 := by
  have some : ∃ a, A a ≠ 0 := by
    by_contra! h
    exact ne (LinearMap.ext h)
  obtain ⟨a,na⟩ := some
  obtain ⟨g,hg⟩ := nonzero_at_place strong (ha a) na
  let φ := valueAt (moveBy A (i g)) 1
  have nz : φ ≠ 0 := by
    intro zero
    have h : A a (1*i g) = 0 := DFunLike.congr_fun zero a
    exact hg (by simpa using h)
  have nd := d.map_ne_zero_iff.mpr nz
  have nb : B (d φ) ≠ 0 := fun h => nd (inj (h.trans (map_zero B).symm))
  obtain ⟨h,hh⟩ := nonzero_at_place strong (hb _) nb
  refine ⟨g,h,?_⟩
  change B (d φ) (1*i h) ≠ 0
  rwa [one_mul]

end
end ACSP.Balls
