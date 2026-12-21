import ACSP.CechAcyclicCover

/-!
# Shifting a positive Čech class through a flasque middle term

Choose a cocycle and a primitive in the middle term. Modulo the
initial sheaf the primitive becomes a cocycle one degree lower.
-/
namespace ACSP.Inversion.ProjectivePair.Cech
open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical
noncomputable section
variable {X : Scheme.{0}} {o : X} {s : X ⟶ X}
    {k : Type} [Field k] (p : X ⟶ Spec (CommRingCat.of k))
    (D : Atlas X s o) (S : ShortComplex X.Modules)

variable [CharP k 2]

theorem class_eq {L : X.Modules} {n : ℕ} {x y : (d p L D (n+1)).ker} :
    (Submodule.Quotient.mk x : positiveCech p L D n) = Submodule.Quotient.mk y ↔
      ∃ b, d p L D n b = x.val - y.val := by
  rw [Submodule.Quotient.eq]
  exact ⟨fun ⟨b,h⟩ => ⟨b,congrArg Subtype.val h⟩,fun ⟨b,h⟩ => ⟨b,Subtype.ext h⟩⟩

variable [Mono S.f] [TopCat.Presheaf.IsFlasque S.X₂.presheaf]

theorem shift_class_inj (ex : S.Exact) (n : ℕ)
    (onto : ∀ J : indices D n, Function.Surjective (S.g.app (region D J.val))) :
    Nonempty (positiveCech p S.X₁ D (n+1) ↪ positiveCech p S.X₃ D n) := by
  choose c hc using fun x : positiveCech p S.X₁ D (n+1) =>
    Submodule.Quotient.mk_surjective (boundaryMap p S.X₁ D (n+1)).range x
  choose b hb closed using fun x => terms_primitive p D S (LinearMap.mem_ker.mp (c x).property)
  let z := fun x => (⟨onTerms p D S.g (n+1) (b x),
    LinearMap.mem_ker.mpr (closed x)⟩ : (d p S.X₃ D (n+1)).ker)
  refine ⟨fun x => Submodule.Quotient.mk (z x),?_⟩
  intro x y eq
  obtain ⟨v,hv⟩ := (class_eq p D (n := n) (x := z x) (y := z y)).mp eq
  obtain ⟨a,rfl⟩ := terms_onto p D S n onto v
  refine (hc x).symm.trans (Eq.trans ?_ (hc y))
  apply (class_eq p D).mpr
  refine terms_complete p D S ex (b := b x - b y) ?_ (square p S.X₂ D n a) ?_
  · rw [map_sub,hb,hb,map_sub]
  rw [← map_d,map_sub]
  exact hv

end
end ACSP.Inversion.ProjectivePair.Cech
