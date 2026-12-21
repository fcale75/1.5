import ACSP.IntegralAway

/-!
# The surface calculation with a fixed adelic group of similitudes

The group over the rationals is defined by the Gram matrix. Its adelic
group has the form T × G where T is the group away from t and G the
product at t. A closed embedding of the special unitary completion
and the rational diagrams determine the lattices at every level.
-/
namespace ACSP.Picard.Sim
open Matrix Depth Shear Topology Hermitian Hermitian.QuaternionModel NumberField Arithmetic
open scoped Matrix
noncomputable section
variable {F D A I k : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Group A] [TopologicalSpace A] [Field k] {t q : ℕ} [Fact t.Prime]
    {Q : QuaternionModel F D} {u : Fin 3 → Fˣ} (z : Q.PlaneFrame u)
local notation "E" => QuadraticAlgebra F Q.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ Q.a + 0*r) := Q.field_condition
local instance : NumberField E := NumberField.of_module_finite F E

structure AdelicSurface (k : Type) [Field k] (d : specialGroup z →* A)
    (w : Split ℚ_[t] I →* A) (q : ℕ) (Y : I → Mat ℚ_[t]) where
  H : GL (Fin 3) E
  gram : ∀ i j, (Q.hermitian u).h (z.vectors i) (z.vectors j) = Q.quad (H.val i j)
  σ : I → E →+* ℚ_[t]
  C : I → GL (Fin 3) ℚ_[t]
  T : Type
  [groupT : Group T]
  [topT : TopologicalSpace T]
  [contT : IsTopologicalGroup T]
  [tdT : TotallyDisconnectedSpace T]
  [sepT : T2Space T]
  δ : GU H.val →* T
  square : Square d (frameInclusion z) δ (atSplit σ C)
  split : square.SplitAt w Y
  K : OpenSubgroup T
  integral : IntegralAway t δ K.toSubgroup
  covers : Covers σ
  compact : IsCompact (K : Set T)
  spectral : ∀ U : OpenSubgroup T, U ≤ K →
    Nonempty (Cosets.SpectralInput δ (atSplit σ C) U.toSubgroup k)

variable [IsTotallyReal F] [Finite I] {d : specialGroup z →* A}
    {w : Split ℚ_[t] I →* A} {Y : I → Mat ℚ_[t]}

set_option maxHeartbeats 750000 in
theorem AdelicSurface.cohomology (S : AdelicSurface z k d w q Y)
    (i : I) (tk : (t:k) ≠ 0) (hd : Q.definite) :
    Cohomology k d (w.comp (splitMap (PadicInt.subring t) t (2*q) Y)) := by
  obtain @⟨H,gram,σ,C,T,_,_,_,_,_,δ,sq,split,K,integ,cov,cp,spec⟩ := S
  have : CompactSpace K.toSubgroup := isCompact_iff_compactSpace.mp cp
  have level := integ.levels (H := H) cov C q
  refine frame_tower z tk gram level i hd (sq.compact K q cp) (sq.level K q)
    (sq.cont K q) (sq.kernel w Y K q split) (Cosets.record δ (atSplit σ C) K q)
    (sq.compatible K q) ?_
  intro N
  obtain ⟨s⟩ := spec _ (shrink_le K N)
  exact sq.geometry w Y K q split N (Cosets.free_split _ _ _ _ i) s

end
end ACSP.Picard.Sim
