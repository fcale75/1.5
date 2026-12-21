import ACSP.Hecke
import ACSP.Inertia
import ACSP.TwoMarks

/-!
# The Hecke comparison for the division-place case of Lemma 4.8

Keep the two class sets separate. The lattice L has full level at p, while
the ambient space V accommodates the projections of the extended vector to
the two signs and all its local translates. No lifting of these projections
is required. The number field and local correspondence inputs appear as
hypotheses. In particular the scalar-inertia implication is an input.
-/
namespace ACSP.Hecke

open Matrix

variable {R k K L V Q I W : Type*} [CommRing R] [IsDomain R] [Field k] [Field K]
  [AddCommGroup L] [Module R L] [AddCommGroup V] [Module k V]
  [Group W] [Finite I]

/-- A characteristic-zero simultaneous eigenbasis on a lattice of full level
at p, together with its residual Hecke action and restrictions to wild
inertia W. The Frobenius condition concerns one i and one w at a time. -/
structure Systems (σ : R →+* k) (ι : R →+* K) (red : L →ₛₗ[σ] V)
    (t : Q → V →ₗ[k] V) (I W : Type*) [Group W] where
  T : Q → L →ₗ[R] L
  reduce : ∀ q z, red (T q z) = t q (red z)
  coord : I → L →ₛₗ[ι] K
  eig : I → Q → R
  eigen : ∀ i q z, coord i (T q z) = ι (eig i q) * coord i z
  sep : ∀ z, (∀ i, coord i z = 0) → z = 0
  inertia : I → W →* GL (Fin 2) R
  odd : ∀ i w, ∃ m : ℕ, Odd m ∧ inertia i w ^ m = 1
  frobenius : ∀ i w, ∃ q, σ (eig i q) = σ (inertia i w).val.trace

variable {σ : R →+* k} {ι : R →+* K} {red : L →ₛₗ[σ] V} {t : Q → V →ₗ[k] V}
  (D : Systems σ ι red t I W)

/-- Only use the local depth theorem on components with scalar wild inertia.
U is right translation by the principal norm-one unit. -/
def ScalarDepth (U : L →ₗ[R] L) : Prop :=
  ∀ i, (∀ w, ∃ d : R, (D.inertia i w).val = d • (1 : Matrix (Fin 2) (Fin 2) R)) →
    ∀ z, D.coord i (U z) = D.coord i z

/-- The nonzero part (u-1)x would supply a system of residual trace zero
on all of wild inertia, in which u acts nontrivially. -/
theorem fixed_of_neighbors (U : L →ₗ[R] L) (u : V →ₗ[k] V)
    (compat : ∀ z, red (U z) = u (red z))
    (depth : ScalarDepth D U) (comm : ∀ q z, t q (u z) = u (t q z))
    (v : L) (neighbors : ∀ q, u (t q (red v)) = t q (red v)) :
    u (red v) = red v := by
  by_contra ne
  have nz : red (U v - v) ≠ 0 := by rwa [map_sub, compat, sub_ne_zero]
  have killed : ∀ q, t q (red (U v - v)) = 0 := by
    intro q
    rw [map_sub,compat,map_sub,comm,neighbors,sub_self]
  obtain ⟨i,hi,zero⟩ := find_system σ ι red D.T t D.reduce D.coord D.eig D.eigen D.sep
    (U v - v) nz killed
  have scalar (w : W) : ∃ d : R, (D.inertia i w).val = d • (1 : Matrix (Fin 2) (Fin 2) R) := by
    obtain ⟨q,hq⟩ := D.frobenius i w
    exact Inertia.scalar_of_odd_order σ _ (hq.symm.trans (zero q)) (D.odd i w)
  exact hi (by rw [map_sub,depth i scalar v,sub_self])

variable {P G Y : Type*} [Field P] [TopologicalSpace P] [Group G]
  [Group.IsPerfect G] [IsSimpleGroup (G ⧸ Subgroup.center G)]
  [AddCommGroup Y] [Module k Y]

/-- Combining opposite signs, strong approximation away from p, and the
preceding characteristic-zero argument, the extended vector is u-fixed. -/
theorem fixed_of_marks {ω : Bool → G →* Y ≃ₗ[k] Y}
    (pair : Marks.Pair P ω) (ρ : G →* V ≃ₗ[k] V)
    (U : L →ₗ[R] L) (u : V →ₗ[k] V) (compat : ∀ z, red (U z) = u (red z))
    (depth : ScalarDepth D U) (comm : ∀ q z, t q (u z) = u (t q z))
    (off_p : ∀ z, (∀ g, ρ g z = z) → u z = z)
    (v : L) (proj : Bool → V →ₗ[k] V) (sum : ∀ z, proj false z + proj true z = z)
    (marks : ∀ i, Marks.ComesFrom ρ (ω i) (proj i (red v)))
    (comm_p : ∀ q g z, t q (ρ g z) = ρ g (t q z))
    (sign : Q → Bool)
    (moves : ∀ q i, proj i (t q (red v)) = t q (proj (i ^^ sign q) (red v)))
    (dup : ∀ q, ∃ q', sign q' = !(sign q) ∧ t q' (red v) = t q (red v)) :
    u (red v) = red v := by
  apply fixed_of_neighbors D U u compat depth comm v
  intro q
  exact off_p _ (Marks.compared_fixed pair ρ _ t proj sum marks comm_p sign moves dup q)

end ACSP.Hecke
