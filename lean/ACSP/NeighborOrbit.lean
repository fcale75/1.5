import ACSP.ScaledOrbit
import ACSP.Neighbors

/-!
# Individual neighbor terms on an orbit of the norm-one group

At a point ah = γe(t)u, the argument of a unipotent translate of
the summand indexed by h is conjugated by uh⁻¹. Its determinant
therefore gives the scale of the corresponding unipotent orbit.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Multiplicative Matrix
noncomputable section
variable {P A T k : Type} [Field P] [Group A] [Group T] [Field k]
    {e : T →* A} {i : SL P →* T} {O : Subring P} {Γ U : Subgroup A}
    {z : T → k} {x : A → k}

structure SplitCoordinate (e : T →* A) (i : SL P →* T) (O : Subring P) where
  B : A →* (Matrix (Fin 2) (Fin 2) P)ˣ
  coord : ∀ g, (B (e (i g))).val = g.val
  v : P → ℤ
  mul : ∀ a b, a ≠ 0 → b ≠ 0 → v (a*b) = v a + v b
  unit : ∀ a : O, IsUnit a → v a = 0

namespace SplitCoordinate
variable (C : SplitCoordinate e i O)

def ord (a : A) := C.v (C.B a).val.det

theorem nd (a : A) : (C.B a).val.det ≠ 0 :=
  (isUnit_iff_isUnit_det _ |>.mp (C.B a).isUnit).ne_zero

theorem ord_mul (a b : A) : C.ord (a*b) = C.ord a + C.ord b := by
  unfold ord
  rw [map_mul,Units.val_mul,det_mul,C.mul _ _ (C.nd a) (C.nd b)]

theorem ord_inv (a : A) : C.ord a⁻¹ = -C.ord a := by
  have m := C.ord_mul 1 1
  rw [one_mul] at m
  have h := C.ord_mul a a⁻¹
  rw [mul_inv_cancel] at h
  omega

theorem ord_local (g : SL P) : C.ord (e (i g)) = 0 := by
  unfold ord
  rw [C.coord,g.property]
  exact C.unit 1 isUnit_one

variable [TopologicalSpace T] [TopologicalSpace A] {Δ : Subgroup T}

theorem conjugate (ap : Approximation e i Δ Γ) (b : A) (g : SL P) :
    ∃ g' : SL P, b * e (i g) = e (i g') * b ∧ g'.val * (C.B b).val = (C.B b).val * g.val := by
  obtain ⟨g',eq⟩ := ap.normal_p b⁻¹ g
  have h : b * e (i g) = e (i g') * b := by
    simpa [← mul_assoc] using congrArg (fun a => b*a*b) eq
  have hh := congrArg (fun a => (C.B a).val) h.symm
  simp only [map_mul,Units.val_mul,C.coord] at hh
  exact ⟨g',h,hh⟩

theorem orbit (ap : Approximation e i Δ Γ) (ex : Extends e Γ U z x) (a h : A) :
    along (e.comp i) a h x = 0 ∨
    ∃ u ∈ U, ∃ t g, along (e.comp i) a h x =
      sample i t (C.B (u*h⁻¹)).val.det (right k (i g) z) := by
  by_cases hit : ∃ t, Represents e Γ U (a*h) t
  case neg =>
    left
    funext r
    obtain ⟨g,eq⟩ := ap.normal_p h (n r.toAdd)
    change x (a * e (i (n r.toAdd)) * h) = 0
    rw [mul_assoc,eq,← mul_assoc]
    exact ex.vanish i (fun u _ g => (C.conjugate ap u g).imp fun _ h => h.1) hit g
  right
  obtain ⟨t,γ,hγ,u,hu,eq⟩ := hit
  let b := u*h⁻¹
  choose p hp hp' using C.conjugate ap b
  obtain ⟨w,adj⟩ := adjust (C.B b) rfl hp'
  refine ⟨u,hu,t*i w⁻¹,w*p 1,?_⟩
  funext r
  let c := (C.B b).val.det
  have key : w⁻¹ * n (c*r.toAdd) * (w*p 1) = p (n r.toAdd) := by
    rw [mul_assoc,← adj,mul_one,inv_mul_cancel_left]
  change x (a * e (i (n r.toAdd)) * h) =
    z (t*i w⁻¹ * i (n (c*r.toAdd)) * i (w*p 1))
  rw [mul_assoc t,mul_assoc t,← map_mul,← map_mul,key]
  apply ex.on_class
  refine ⟨γ,hγ,u,hu,?_⟩
  have ha : a = γ * e t * b := by unfold b; rw [← mul_assoc,← eq,mul_inv_cancel_right]
  rw [ha,mul_assoc (γ*e t),hp,map_mul e]
  unfold b
  group

end SplitCoordinate
end
end ACSP.Balls
