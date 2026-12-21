import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Tactic.Group

/-!
# Extending a function from the norm-one classes

The coarse level V cuts out the stabilizer needed for b. The fine level U
ensures that a rational norm arising from U can be removed by a rational
scalar in V. Only this last assertion uses the theorem on global units.
-/
namespace ACSP.ClassSet

variable {A T N k : Type*} [Group A] [Group T] [CommGroup N] [Zero k]
    {Γ U V : Subgroup A} {Δ W : Subgroup T} {e : T →* A}

/-- The part of the level choice that is needed for descent. -/
structure Level (e : T →* A) (ν : A →* N) (Γ U V : Subgroup A)
    (Δ W : Subgroup T) : Prop where
  injective : Function.Injective e
  one : ∀ t, ν (e t) = 1
  rational : ∀ a ∈ Γ, ν a = 1 → ∃ t ∈ Δ, e t = a
  coarse : ∀ a ∈ V, ν a = 1 → ∃ t ∈ W, e t = a
  refine : U ≤ V
  units : ∀ a ∈ Γ, ∀ u ∈ U, ν a * ν u = 1 →
    ∃ c ∈ Subgroup.center A, c ∈ Γ ∧ c ∈ V ∧ ν c = ν a

/-- Equality of classes on the larger group implies equality on the
norm-one group at the original level. -/
theorem descend {ν : A →* N} (l : Level e ν Γ U V Δ W)
    {a u : A} (ha : a ∈ Γ) (hu : u ∈ U) {s t : T} (h : e s = a * e t * u) :
    ∃ δ ∈ Δ, ∃ w ∈ W, s = δ * t * w := by
  have norm := congrArg ν h
  simp only [map_mul,l.one,mul_one] at norm
  obtain ⟨c,hc,hγ,hv,hn⟩ := l.units a ha u hu norm.symm
  obtain ⟨δ,d,ed⟩ := l.rational _ (Γ.mul_mem ha (Γ.inv_mem hγ)) (by simp [hn])
  obtain ⟨w,b,ew⟩ := l.coarse _ (V.mul_mem hv (l.refine hu))
    (by rw [map_mul,hn,norm])
  refine ⟨δ,d,w,b,l.injective ?_⟩
  rw [h,map_mul,map_mul,ed,ew]
  have com : e t * c = c * e t := (Subgroup.mem_center_iff.mp hc) _
  rw [mul_assoc (a*c⁻¹),← mul_assoc (e t) c,com]
  group

def Represents (e : T →* A) (Γ U : Subgroup A) (a : A) (t : T) : Prop :=
  ∃ γ ∈ Γ, ∃ u ∈ U, a = γ * e t * u

variable {b : T → k} {x : A → k}

structure Extends (e : T →* A) (Γ U : Subgroup A) (b : T → k) (x : A → k) : Prop where
  on_class : ∀ a t, Represents e Γ U a t → x a = b t
  off_class : ∀ a, (¬∃ t, Represents e Γ U a t) → x a = 0

theorem extend {ν : A →* N} (l : Level e ν Γ U V Δ W) (b : T → k)
    (left : ∀ δ ∈ Δ, ∀ t, b (δ*t) = b t)
    (right : ∀ w ∈ W, ∀ t, b (t*w) = b t) :
    ∃ x : A → k, Extends e Γ U b x := by
  classical
  have unique (a : A) (s t : T) (hs : Represents e Γ U a s) (ht : Represents e Γ U a t) :
      b s = b t := by
    obtain ⟨γ,hγ,u,hu,h⟩ := hs
    obtain ⟨η,hη,v,hv,g⟩ := ht
    have eq : e s = γ⁻¹ * η * e t * (v * u⁻¹) := by
      calc
        e s = γ⁻¹ * (γ * e s * u) * u⁻¹ := by group
        _ = _ := by rw [← h,g]; group
    obtain ⟨δ,hd,w,hw,rfl⟩ :=
      descend l (Γ.mul_mem (Γ.inv_mem hγ) hη) (U.mul_mem hv (U.inv_mem hu)) eq
    rw [right w hw,left δ hd]
  let x := fun a => if h : ∃ t, Represents e Γ U a t then b h.choose else 0
  refine ⟨x,?_,?_⟩
  · intro a t ht
    have h : ∃ t, Represents e Γ U a t := ⟨t,ht⟩
    unfold x
    rw [dite_eq_left h]
    exact unique a _ _ h.choose_spec ht
  · intro a h
    exact dite_eq_right h

theorem Extends.restrict (h : Extends e Γ U b x) (t : T) : x (e t) = b t :=
  h.on_class _ _ ⟨1,Γ.one_mem,1,U.one_mem,by simp⟩

theorem Represents.translate {a γ u : A} {t : T} (d : Represents e Γ U a t)
    (hγ : γ ∈ Γ) (hu : u ∈ U) : Represents e Γ U (γ*a*u) t := by
  obtain ⟨δ,hδ,w,hw,rfl⟩ := d
  exact ⟨γ*δ,Γ.mul_mem hγ hδ,w*u,U.mul_mem hw hu,by group⟩

theorem Extends.invariant (h : Extends e Γ U b x) {γ u : A}
    (hγ : γ ∈ Γ) (hu : u ∈ U) (a : A) : x (γ*a*u) = x a := by
  by_cases inClass : ∃ t, Represents e Γ U a t
  · obtain ⟨t,d⟩ := inClass
    exact (h.on_class _ t (d.translate hγ hu)).trans (h.on_class _ t d).symm
  rw [h.off_class a inClass]
  apply h.off_class
  rintro ⟨t,d⟩
  exact inClass ⟨t,by simpa [← mul_assoc] using
    (d.translate (Γ.inv_mem hγ) (U.inv_mem hu))⟩

/-- If right translation preserves the union of the norm-one components,
its complement contributes zero to every coefficient on that orbit. -/
theorem Extends.vanish {G : Type*} [Group G] (h : Extends e Γ U b x)
    (i : G →* T) (normalizes : ∀ u ∈ U, ∀ g, ∃ g' : G, u*e (i g) = e (i g')*u)
    {a : A} (out : ¬ ∃ t, Represents e Γ U a t) (g : G) : x (a*e (i g)) = 0 := by
  apply h.off_class
  rintro ⟨t,γ,hγ,u,hu,eq⟩
  obtain ⟨g',hg⟩ := normalizes u hu g⁻¹
  apply out
  refine ⟨t*i g',γ,hγ,u,hu,?_⟩
  calc
    a = (a*e (i g))*e (i g⁻¹) := by simp
    _ = _ := by rw [eq,mul_assoc (γ*e t),hg,map_mul]; group

end ACSP.ClassSet
