import ACSP.HurwitzCentralExtensions

/-! # Finite central extensions suffice for arbitrary coefficients of characteristic two

The finitely many values of any cocycle span a finite additive subgroup.
-/
namespace ACSP.Hurwitz.Multiplier
open groupCohomology
noncomputable section
variable {G : Type} [Group G]

variable [Finite G] (k : Type) [Field k] [CharP k 2]

theorem Splits.binary (h : Splits G) (f : G × G → k)
    (law : ∀ g l r, f (g*l,r) + f (g,l) = f (l,r) + f (g,l*r)) :
    ∃ u : G → k, ∀ g l, u l - u (g*l) + u g = f (g,l) := by
  let : Module (ZMod 2) k := AddCommGroup.zmodModule (fun x : k => by
    rw [nsmul_eq_mul,CharP.cast_eq_zero k 2,zero_mul])
  let V := Submodule.span (ZMod 2) (Set.range f)
  have : Module.Finite (ZMod 2) V := Module.Finite.span_of_finite _ (Set.finite_range f)
  have : Finite V := Module.finite_of_finite (ZMod 2)
  let b (g l : G) : V := ⟨f (g,l),Submodule.subset_span ⟨(g,l),rfl⟩⟩
  obtain ⟨u,eq⟩ := h.coboundary b (fun g l r => Subtype.ext (law g l r))
  exact ⟨fun g => (u g).val,fun g l => congrArg Subtype.val (eq g l)⟩

theorem Splits.vanishes (h : Splits G) : Subsingleton (H2 (Rep.trivial k G k)) := by
  let V := Rep.trivial k G k
  have zero (x : H2 V) : x = 0 := by
    refine H2_induction_on x (fun z => (H2π_eq_zero_iff z).mpr ?_)
    obtain ⟨u,eq⟩ := h.binary k z ((mem_cocycles₂_iff _).mp z.property)
    refine ⟨u,?_⟩
    funext p
    exact eq p.1 p.2
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

end
end ACSP.Hurwitz.Multiplier
