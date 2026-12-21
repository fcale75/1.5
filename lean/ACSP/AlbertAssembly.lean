import ACSP.NormalSubgroups
import ACSP.AlbertExtension
import ACSP.AlbertContraction

/-!
# The two-point argument for the Albert group

The data at r select the algebra. At v the action on a single point
and extension of the quaternionic matrix entries suffice.
-/
namespace ACSP.Cayley.Double
open Matrix Hermitian Detection Topology
open scoped Matrix commutatorElement Matrix.Norms.Elementwise
noncomputable section

variable {F V : Type} [Field F] [CharZero F] [NonAssocRing V] [Module F V] [StarRing V]
    [IsScalarTower F V V] [SMulCommClass F V V] [Nontrivial V] [FiniteDimensional F V]
    {M : Composition F V} {d : Fˣ} {S : ScalarStar F V}
    {K D O : Type} [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Ring D] [StarRing D] [Algebra K D] [TopologicalSpace D] [IsTopologicalRing D]
    [ContinuousSMul K D] [ContinuousStar D] [T2Space D] [FiniteDimensional K D]
    [NoZeroDivisors D] [NonAssocRing O] [Module K O] [StarRing O]
    [IsScalarTower K O O] [SMulCommClass K O O] [Nontrivial O]
    (B : QuaternionModel K D) (C : Coordinates K D O) {b : Kˣ} {N : Composition K O}
    [TopologicalSpace O] [IsTopologicalAddGroup O] [ContinuousSMul K O]
    {T : ScalarStar K O} {σ : F →+* K} (e : Composition.Extension M N σ)
    {A : Type} [Group A] [TopologicalSpace A]
local notation "Γ" => automorphisms (weights d) S
local notation "G" => automorphisms (weights b) T
local notation "J" => space (weights b) T
local notation "I" => Composition.Subplane M σ

variable {L X : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [NormedEntries X] [NormedSpace L X] [StarRing X] [FiniteDimensional L X]
    [IsScalarTower L X X] [SMulCommClass L X X]
    {c : Lˣ} {Y : ScalarStar L X} {N' : Composition L X} {τ : F →+* L}
    (f : Composition.Extension M N' τ)
local notation "U" => automorphisms (weights c) Y

theorem commute_factor {H A : Type} [Group H] [Group A] (v : Factor H A)
    {x : H} {y : A} (h : Commute x (v.proj y)) : Commute (v.incl x) y := by
  let z := v.incl (v.proj y)
  have e : v.proj (z⁻¹ * y) = 1 := by rw [map_mul,map_inv]; unfold z; rw [v.left,inv_mul_cancel]
  have hz : Commute (v.incl x) z := h.map v.incl
  simpa using hz.mul_right (v.apart x _ e)

omit [Nontrivial V] [FiniteDimensional F V] in
theorem rational_axis_order {H : Type} [Ring H] [StarRing H] [Algebra F H]
    (Q : QuaternionModel F H) (W : Coordinates F H V) {s : Γ} (hs : IsAxis s) :
    s * s = 1 := by
  rw [← W.unique_axis Q hs,← map_mul]
  have i : axis (D := H) d * axis d = 1 := mul_inv_cancel _
  rw [i,map_one]

set_option maxHeartbeats 300000 in
include B C e f in
theorem assemble
    [TopologicalSpace G] [TopologicalSpace U] [IsTopologicalGroup U]
    (top : IsInducing (fun g : G => fun y : J => (g.val y).val))
    (tv : IsInducing (fun g : U => fun y : space (weights c) Y => (g.val y).val))
    (cr : Continuous N.re) (cn : Continuous N.norm)
    (r : Factor G A) (ci : Continuous r.incl) (cp : Continuous r.proj)
    (v : Factor U A) (vi : Continuous v.incl) (vp : Continuous v.proj)
    (ρ : Γ →* A) (dense : DenseRange ρ)
    (extR : ∀ g i j, (moved (r.proj (ρ g))).val i j = e.ι ((moved g).val i j))
    (extV : ∀ g i j, (moved (v.proj (ρ g))).val i j = f.ι ((moved g).val i j))
    (W : ∀ P : I, Coordinates F P.algebra V) (agree : ∀ P, (W P).incl = P.toPair.map)
    {E R : I → Type} [∀ P, Group (E P)] [∀ P, Ring (R P)] [∀ P, StarRing (R P)]
    [∀ P, Algebra L (R P)]
    (Q : ∀ P, QuaternionModel L (R P)) (Z : ∀ P, Coordinates L (R P) X)
    (q : ∀ P : I, isometries (gram (D := P.algebra) (d : F)) →* E P)
    (η : ∀ P, E P →* A)
    (l : ∀ P, Factor (isometries (gram (D := R P) (c:L))) (E P))
    (fac : ∀ P y, η P ((l P).incl y) = v.incl ((Z P).subgroup (Q P) c Y y))
    (entries : ∀ P x i j, (Z P).incl (((l P).proj (q P x)).val.val i j) =
      f.ι ((W P).incl (x.val.val i j)))
    {s : Γ} (hs : IsAxis s) (hv : IsAxis (v.proj (ρ s)))
    (normal : CentralOrFull U)
    {r₀ : L} (square : r₀^2 = -(c:L))
    (roots : ∀ α : Lˣ →* U, (∀ u, IsRotation c (circle square u) (α u)) →
      Nonempty (RootGroups α)) :
    s ∉ Subgroup.center Γ ∧ v.proj (ρ s) ∉ Subgroup.center U ∧
    ∃ t : U, Subgroup.closure (contracted (v.incl.rangeRestrict t)) = ⊤ ∧
    Commute (v.incl t) (ρ s) ∧
    Nonempty (Planes (albertAction tv) (MonoidHom.id Γ) ρ q
      (fun P => (W P).subgroup P.toPair.model d S) η l v s (v.incl t) (fun P => Mat (R P))) := by
  obtain ⟨Z₀,op,acc,pts⟩ := choose_lift B C e top cr cn r ci cp ρ extR W agree hs
  obtain ⟨P⟩ := choose_index dense op acc pts
  have nv := axis_outside_center (Q P) c (Z P) hv
  have : Group.IsPerfect U := normal.perfect nv
  have : IsSimpleGroup (U ⧸ Subgroup.center U) := normal.simple nv
  have ns : s ∉ Subgroup.center Γ := by
    rw [← (W P).unique_axis P.toPair.model hs]
    exact axis_noncentral P.toPair.model (W P) S d
  obtain ⟨_,t,ht,gen⟩ := choose_rotation (Q P) (Z P) Y square v vi roots
  have inv := rational_axis_order P.toPair.model (W P) hs
  have cm := commute_factor v (rotation_commutes (Q P) c (Z P) ht hv)
  refine ⟨ns,nv,t,gen,cm,⟨planes tv Q Z (q := q) (φ := fun P => (W P).subgroup P.toPair.model d S) (l := l) vp vi fac inv hv ht ?_⟩⟩
  refine ⟨Z₀,op,acc,?_⟩
  intro g hg
  obtain ⟨P',x,m,eq⟩ := pts g hg
  exact ⟨P',x,m,extend_axis (W P') (Z P') f x ((l P').proj (q P' x))
    (entries P' x) (extV g) eq⟩

end
end ACSP.Cayley.Double
