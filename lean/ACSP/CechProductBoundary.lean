import ACSP.CechSheafReflection

/-!
# The effect of multiplication on boundaries

A map of sheaves acts on the individual components of the Čech
complex. On the origin chart its effect on the fiber is determined
by the image of one basis section. In ideal cohomology, boundaries
of zero-cochains vanishing at the origin disappear.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] {p : X ⟶ Spec (CommRingCat.of k)} {D : Atlas X s o}
    {L M P : X.Modules} {U : X.Opens}
    {α : L ⟶ (Scheme.Modules.pushforward s).obj L}
    {η : M ⟶ (Scheme.Modules.pushforward s).obj M}
    {inv : s ≫ s = 𝟙 X} {over : s ≫ p = p}
    {N Z : Type} [AddCommGroup N] [Module k N] [AddCommGroup Z] [Module k Z]
    {E : Evaluation k N Z} [CharP k 2]


/-- Comparison with ideal cohomology. The normalization involves
just one zero-cochain lifting the unit of the fiber. -/
structure IdealComparison (B : BasisAtZero p M D) (P : X.Modules) (E : Evaluation k N Z) where
  atZero : term p P D {o} →ₗ[k] k
  scale_zero : ∀ a x, atZero (scale p P D a x) =
    (Spec.preimage B.point).hom a * atZero x
  compare : cycles p D P →ₗ[k] N
  kill : ∀ c : group p P D 0, atZero (c (originIndex D)) = 0 → compare (delta p D P c) = 0
  unit : ∃ c : group p P D 0, atZero (c (originIndex D)) = 1 ∧ compare (delta p D P c) = E.ι 1

variable {B : BasisAtZero p M D} (G : IdealComparison B P E)

theorem compare_boundary (b : group p P D 0) :
    G.compare (delta p D P b) = E.ι (G.atZero (b (originIndex D))) := by
  obtain ⟨c,one,unit⟩ := G.unit
  let a := G.atZero (b (originIndex D))
  have h := G.kill (b - a • c) (by
    erw [Pi.sub_apply,Pi.smul_apply,map_sub,map_smul,one,smul_eq_mul,mul_one]
    exact sub_self _)
  rw [map_sub,map_smul,map_sub,map_smul,unit,← map_smul,smul_eq_mul,mul_one] at h
  exact sub_eq_zero.mp h

theorem product_boundary (f : M ⟶ P) (b : group p M D 0) :
    G.compare (onCycles p D f (delta p D M b)) =
      E.ι (fiber B (b (originIndex D)) *
        G.atZero (onSections p f (region D {o}) B.τ)) := by
  rw [map_delta,compare_boundary]
  let x : term p M D {o} := b (originIndex D)
  change E.ι (G.atZero (onSections p f (region D {o}) x)) =
    E.ι (fiber B x * G.atZero (onSections p f (region D {o}) B.τ))
  obtain ⟨a,ha⟩ := B.basis.surjective x
  change scale p M D a B.τ = x at ha
  rw [← ha,onSections_scale,G.scale_zero,fiber_scale]

variable [IsAffineHom (pullback.diagonal (terminal.from X))]
    [IsAlgClosed k] [LocallyOfFiniteType p]
    (C : SquareChart η D over) (lin : Linearized η inv) (van : indexOne p M D)
    (only : OnlyOrigin p s o)

abbrev geometricCover := (complex (C.symmetry lin) van).cover only

theorem product_value (G : IdealComparison C.toBasisAtZero P E) (f : M ⟶ P)
    (b : (geometricCover C lin van only).C 0) :
    G.compare (onCycles p D f ((geometricCover C lin van only).boundary b)) =
      E.ι ((geometricCover C lin van only).ev b *
        G.atZero (onSections p f (region D {o}) C.τ)) :=
  product_boundary G f b

end
end ACSP.Inversion.ProjectivePair.Cech
