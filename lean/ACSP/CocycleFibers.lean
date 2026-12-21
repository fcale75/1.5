import ACSP.Transgressed

/-!
# Equality in the metaplectic kernel

Changing a splitting without changing its restriction to the kernel
adds a cochain downstairs. Conversely, if the two cocycles differ by
a continuous coboundary downstairs, subtract that cochain upstairs.
The remaining difference is a continuous character.
-/
namespace ACSP.Kernel
open Topology
attribute [local instance] conjugation
noncomputable section
variable {R E G : Type} [Group R] [Group E] [Group G] [TopologicalSpace E]
    [TopologicalSpace G] {ρ : R →* G} {p : E →* G}
    {f g : circleCharacters E p.ker} {b d : splitCocycles ρ}

theorem Transgressed.unique (q : IsQuotientMap p) (h : Transgressed p f b)
    (k : Transgressed p f d) : metaClass ρ b = metaClass ρ d := by
  obtain ⟨t,c,ht,rt⟩ := h
  obtain ⟨s,a,hs,rs⟩ := k
  have fixed (x y : E) (e : p x = p y) : t x - s x = t y - s y := by
    obtain ⟨z,rfl⟩ := same_image e
    have e₁ := ht x z.val
    have e₂ := hs x z.val
    rw [MonoidHom.mem_ker.mp z.property,b.property.2.2.1,rt] at e₁
    rw [MonoidHom.mem_ker.mp z.property,d.property.2.2.1,rs] at e₂
    rw [← sub_eq_zero.mp e₁,← sub_eq_zero.mp e₂,add_sub_add_right_eq_sub]
  obtain ⟨u,cu,hu⟩ := descend_circle q (fun x => t x - s x) (c.sub a) fixed
  apply (QuotientAddGroup.eq_iff_sub_mem (N := boundaries ρ) (x := b) (y := d)).mpr
  refine ⟨u,cu,fun x y => ?_⟩
  obtain ⟨x,rfl⟩ := q.surjective x
  obtain ⟨y,rfl⟩ := q.surjective y
  change b.val (p x,p y) - d.val (p x,p y) = _
  rw [← map_mul,hu,hu,hu,← ht,← hs]
  abel

theorem Transgressed.fiber (cp : Continuous p) (h : Transgressed p f b)
    (k : Transgressed p g d) (e : metaClass ρ b = metaClass ρ d) :
    ∃ χ : E →* Multiplicative Circle, Continuous χ ∧
      ∀ z : p.ker, f.val z - g.val z = (χ z.val).toAdd := by
  obtain ⟨t,c,ht,rt⟩ := h
  obtain ⟨s,a,hs,rs⟩ := k
  obtain ⟨u,cu,hu⟩ :=
    (QuotientAddGroup.eq_iff_sub_mem (N := boundaries ρ) (x := b) (y := d)).mp e
  have rel (x y : G) : b.val (x,y) - d.val (x,y) = u x + u y - u (x*y) := hu x y
  have one : u 1 = 0 := by simpa only [b.property.2.1,d.property.2.1,one_mul,
    sub_self,add_sub_cancel_right] using (rel 1 1).symm
  let v := fun x => t x - s x - u (p x)
  have add (x y : E) : v (x*y) = v x + v y := by
    have r := rel (p x) (p y)
    rw [← ht,← hs,← map_mul] at r
    apply sub_eq_zero.mp
    unfold v
    exact (show _ = (u (p x) + u (p y) - u (p (x*y))) -
        ((t x + t y - t (x*y)) - (s x + s y - s (x*y))) by abel).trans (sub_eq_zero.mpr r.symm)
  let χ := MonoidHom.mk' (fun x => Multiplicative.ofAdd (v x))
    (fun x y => congrArg Multiplicative.ofAdd (add x y))
  refine ⟨χ,show Continuous v from (c.sub a).sub (cu.comp cp),fun z => ?_⟩
  change _ = t z.val - s z.val - u (p z.val)
  rw [rt,rs,MonoidHom.mem_ker.mp z.property,one,sub_zero]

end
end ACSP.Kernel
