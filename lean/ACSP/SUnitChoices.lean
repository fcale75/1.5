import ACSP.SUnitOrbits

/-! # Equivariant choices of units and generators of prime powers

Products over the Galois group preserve the strict signs at infinity
and the support at finite primes. They avoid any choice of representatives
for the orbits, including those with a nontrivial stabilizer.
-/
namespace ACSP.SquareClasses
noncomputable section
open NumberField IsDedekindDomain HeightOneSpectrum Herbrand TwoLines.PrimeGenerator
open scoped Classical
attribute [local instance] primeAction sumAction
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (S : Set (HeightOneSpectrum (𝓞 F)))
local notation "G" => L ≃ₐ[F] L
local notation "W" => InfinitePlace L
local notation "Pr" => HeightOneSpectrum (𝓞 L)
local notation "T" => primesAbove L S

def transport (g : G) : Lˣ →* Lˣ := Units.map g.toRingEquiv.toMonoidHom

def unitTransport (g : G) : (𝓞 L)ˣ →* (𝓞 L)ˣ :=
  Units.map (RingOfIntegers.mapRingEquiv g.toRingEquiv).toMonoidHom

theorem infinite_choices :
    ∃ u : W → (𝓞 L)ˣ, (∀ i j : W, j ≠ i → Real.log (j (ordinary (u i)).val) < 0) ∧
      ∀ (g : G) i, transport g (ordinary (u i)) = ordinary (u (g • i)) := by
  choose v small using NumberField.Units.dirichletUnitTheorem.exists_unit L
  let f := unitTransport (F := F) (L := L)
  have mul (g h : G) (a) : f g (f h a) = f (g*h) a := rfl
  refine ⟨symmetrize f v,?_,fun g i => congrArg ordinary (symmetrize_action f mul v g i)⟩
  intro i j ne
  let a : G → Lˣ := fun g => ordinary (f g (v (g⁻¹ • i)))
  have eq : ordinary (symmetrize f v i) = ∏ g, a g :=
    map_prod (((sUnits (K := L) ∅).subtype).comp (emptyUnits (K := L)).toMonoidHom) (fun g : G => f g (v (g⁻¹ • i))) Finset.univ
  rw [eq,Units.coe_prod,map_prod,Real.log_prod]
  · apply Finset.sum_neg _ Finset.univ_nonempty
    intro g _
    exact small (g⁻¹ • i) (g⁻¹ • j) (fun h => ne ((MulAction.toPerm g⁻¹).injective h))
  exact fun g _ => (InfinitePlace.pos_iff.mpr (a g).ne_zero).ne'

omit [NumberField F] in
theorem oriented_prime (w : Pr) :
    ∃ a : Lˣ, 0 < ord w a ∧ ∀ q : Pr, q ≠ w → ord q a = 0 := by
  obtain ⟨a,h,away⟩ := only_prime w
  rcases lt_or_gt_of_ne h with neg|pos
  · refine ⟨a⁻¹,?_,fun q ne => ?_⟩
    · simpa only [ord,map_inv,toAdd_inv,neg_pos] using neg
    rw [ord,map_inv,toAdd_inv,← ord,away q ne,neg_zero]
  exact ⟨a,pos,away⟩

theorem finite_choices :
    ∃ z : T → Lˣ, (∀ i, 0 < ord i.val (z i)) ∧
      (∀ (i : T) (w : Pr), w ≠ i.val → ord w (z i) = 0) ∧
      ∀ (g : G) i, transport g (z i) = z (g • i) := by
  choose v pos away using fun i : T => oriented_prime i.val
  let f := transport (F := F) (L := L)
  have mul (g h : G) (a) : f g (f h a) = f (g*h) a := rfl
  have eq (i : T) (w : Pr) : ord w (symmetrize f v i) =
      ∑ g : G, ord (conjugatePrime g.toRingEquiv w) (v (g⁻¹ • i)) := by
    rw [symmetrize,ord,map_prod,toAdd_prod]
    exact Finset.sum_congr rfl fun g _ => conjugate_ord _ _ _
  refine ⟨symmetrize f v,fun i => ?_,fun i w ne => ?_,symmetrize_action f mul v⟩
  · rw [eq]
    exact Finset.sum_pos (fun g _ => pos (g⁻¹ • i)) Finset.univ_nonempty
  rw [eq]
  apply Finset.sum_eq_zero
  intro g _
  apply away
  intro bad
  have mem : w ∈ T := by
    change w.under (𝓞 F) ∈ S
    rw [← under_conjugate g.toRingEquiv g.commutes w,bad]
    exact (g⁻¹ • i).property
  have same : g⁻¹ • (⟨w,mem⟩ : T) = g⁻¹ • i := Subtype.ext bad
  exact ne (congrArg Subtype.val ((MulAction.toPerm g⁻¹).injective same))

end
end ACSP.SquareClasses
