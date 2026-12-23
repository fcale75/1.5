import ACSP.HurwitzBinaryNormalizer
import ACSP.HurwitzBinaryMultiplier

/-! # Vanishing of H² from lifting the identity through additive central extensions -/
namespace ACSP.Hurwitz.Multiplier
open Inflation
noncomputable section
variable {G E L : Type} [Group G] [Group E] [Group L] {k : Type} [Field k] [CharP k 2]
open groupCohomology

def BinarySplitting (G k : Type) [Group G] [Field k] : Prop :=
  ∀ {E : Type} [Group E] (p : E →* G), Extension p k → Lifts p (MonoidHom.id G)

@[ext]
structure Total (G k : Type) where
  fst : G
  snd : k

variable (h : BinarySplitting G k)

include h in
omit [CharP k 2] in
theorem BinarySplitting.primitive (f : G → G → k)
    (law : ∀ g l r, f (g*l) r + f g l = f l r + f g (l*r)) :
    ∃ u : G → k, ∀ g l, u l - u (g*l) + u g = f g l := by
  have left (g : G) : f 1 g = f 1 1 := by
    have e := law 1 1 g
    simpa only [one_mul,add_right_inj] using e.symm
  have right (g : G) : f g 1 = f 1 1 := by
    have e := law g 1 1
    simpa only [mul_one,add_left_inj] using e
  let : Group (Total G k) := {
    mul := fun x y => ⟨x.1*y.1,x.2+y.2+f x.1 y.1⟩
    one := ⟨1,-f 1 1⟩
    inv := fun x => ⟨x.1⁻¹,-f 1 1-x.2-f x.1⁻¹ x.1⟩
    mul_assoc := by
      rintro ⟨g,a⟩ ⟨l,b⟩ ⟨r,c⟩
      apply Total.ext
      · exact mul_assoc g l r
      change a+b+f g l+c+f (g*l) r = a+(b+c+f l r)+f g (l*r)
      rw [show a+b+f g l+c+f (g*l) r = a+b+c+(f (g*l) r+f g l) by abel,law]
      abel
    one_mul := by
      rintro ⟨g,a⟩
      exact Total.ext (one_mul g) (show -f 1 1 + a + f 1 g = a by rw [left g]; abel)
    mul_one := by
      rintro ⟨g,a⟩
      exact Total.ext (mul_one g) (show a + -f 1 1 + f g 1 = a by rw [right g]; abel)
    inv_mul_cancel := by
      rintro ⟨g,a⟩
      exact Total.ext (inv_mul_cancel g)
        (show -f 1 1-a-f g⁻¹ g+a+f g⁻¹ g = -f 1 1 by abel) }
  let p : (Total G k) →* G := ⟨⟨Total.fst,rfl⟩,fun _ _ => rfl⟩
  have cent : p.ker ≤ Subgroup.center (Total G k) := by
    rintro ⟨g,a⟩ e
    change g = 1 at e
    subst g
    apply Subgroup.mem_center_iff.mpr
    rintro ⟨l,b⟩
    apply Total.ext
    · exact (mul_one l).trans (one_mul l).symm
    change b+a+f l 1 = a+b+f 1 l
    rw [left,right,add_comm b]
  let z (a : k) : Total G k := ⟨1,a-f 1 1⟩
  have X : Extension p k := by
    refine ⟨fun g => ⟨⟨g,0⟩,rfl⟩,z,?_,?_,?_,?_⟩
    · intro a b
      apply Total.ext (one_mul (1:G)).symm
      change a+b-f 1 1 = a-f 1 1+(b-f 1 1)+f 1 1
      abel
    · intro a b eq
      exact sub_left_inj.mp (show a-f 1 1 = b-f 1 1 from congrArg Total.snd eq)
    · intro a x
      exact ((Subgroup.mem_center_iff.mp (cent (show z a ∈ p.ker from rfl))) x).symm
    · rintro ⟨g,a⟩
      change g = 1 ↔ ∃ b, (⟨1,b-f 1 1⟩ : Total G k) = ⟨g,a⟩
      constructor
      · rintro rfl
        exact ⟨a+f 1 1,by rw [add_sub_cancel_right]⟩
      rintro ⟨b,eq⟩
      exact (congrArg Total.fst eq).symm
  obtain ⟨s,sec⟩ := h p X
  change ∀ g, p (s g) = g at sec
  refine ⟨fun g => -(s g).2,fun g l => ?_⟩
  have e : (s (g*l)).2 = (s g).2+(s l).2+f (p (s g)) (p (s l)) :=
    congrArg Total.snd (map_mul s g l)
  change -(s l).2 - -(s (g*l)).2 + -(s g).2 = _
  rw [e,sec,sec]
  abel


include h in
omit [CharP k 2] in
theorem BinarySplitting.vanishes : Subsingleton (H2 (Rep.trivial k G k)) := by
  let V := Rep.trivial k G k
  have zero (x : H2 V) : x = 0 := by
    refine H2_induction_on x (fun z => (H2π_eq_zero_iff z).mpr ?_)
    obtain ⟨u,eq⟩ := h.primitive (fun g l => z (g,l)) ((mem_cocycles₂_iff _).mp z.property)
    refine ⟨u,?_⟩
    funext p
    exact eq p.1 p.2
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end
end ACSP.Hurwitz.Multiplier
