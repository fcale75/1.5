import ACSP.FrameTower
import ACSP.FrameLevel

/-!
# One comparison on the actual split product

The arithmetic lattice at every smaller level is determined by the
special unitary diagonal and the level on its adelic closure. The
geometric input concerns the ordinary cohomology on that lattice
and the spectral action in the tower with the other places fixed.
-/
namespace ACSP.Picard.Sim
open Hermitian Hermitian.QuaternionModel NumberField Matrix Module Depth Detection Shear Arithmetic
open scoped Matrix
noncomputable section

variable {F D A k I R M₀ B : Type} [Field F] [NumberField F] [IsTotallyReal F]
    [DivisionRing D] [StarRing D] [Algebra F D] [Group A] [TopologicalSpace A]
    [Field k] [Group R] [Group M₀] [Group B] [TopologicalSpace B]
    {t q : ℕ} [Fact t.Prime] {Q : QuaternionModel F D} {u : Fin 3 → Fˣ}
    (z : Q.PlaneFrame u) {d : specialGroup z →* A}
local notation "E" => QuadraticAlgebra F Q.a 0
local instance : Fact (∀ r : F, r ^ 2 ≠ Q.a + 0*r) := Q.field_condition

theorem induced_away {U : OpenSubgroup A} {d : R →* A} {f : R →* M₀} {L : Subgroup M₀}
    (β : U.toSubgroup →* B) (level : ∀ y, f y ∈ L ↔ d y ∈ U)
    (e : lattice d U ≃* L) (he : ∀ y, (e y).val = f y.val) :
    ∃ b : L →* B, (∀ y (h : f y ∈ L), b ⟨_,h⟩ = β ⟨_,(level y).mp h⟩) ∧
      ∀ (ct : Continuous β) (N : OpenNormalSubgroup B),
        Levels.cutGroup b N = (lattice d (Levels.cut ct N)).map f := by
  let j := (d.comp (lattice d U).subtype).codRestrict U.toSubgroup (fun x => x.property)
  let b := (β.comp j).comp e.symm.toMonoidHom
  have compat (y : R) (h : f y ∈ L) : b ⟨_,h⟩ = β ⟨_,(level y).mp h⟩ := by
    let x : lattice d U := ⟨y,(level y).mp h⟩
    have eq : (⟨_,h⟩ : L) = e x := Subtype.ext (he x).symm
    change β (j (e.symm _)) = _
    rw [eq,MulEquiv.symm_apply_apply]
    rfl
  refine ⟨b,compat,fun ct N => le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨y,hy⟩ := e.surjective ⟨x,Levels.cutGroup_le b N hx⟩
    have eq : f y.val = x := (he y).symm.trans (congrArg Subtype.val hy)
    exact ⟨y.val,(Levels.cut_level ct b N level compat _).mp (eq.symm ▸ hx),eq⟩
  rintro x ⟨y,hy,rfl⟩
  exact (Levels.cut_level ct b N level compat _).mpr hy

theorem frame_lattice {G : GL (Fin 3) E} (gram : ∀ i j,
      (Q.hermitian u).h (z.vectors i) (z.vectors j) = Q.quad (G.val i j))
    {L : Subgroup (Pairs E)} {σ : I → E →+* ℚ_[t]} {C : I → GL (Fin 3) ℚ_[t]}
    (S : ComponentGroup G.val L q σ C) (i : I) (hd : Q.definite)
    {U : OpenSubgroup A} (level : ∀ y, frameInclusion z y ∈ L ↔ d y ∈ U) :
    ∃ e : lattice d U ≃* L, ∀ y, (e y).val = frameInclusion z y.val := by
  let H := Q.hermitian u
  let j := Q.quad.toRingHom
  let b := z.basis (Q.first_norm u) (by simp)
  suffices aux : ∀ (v : Fin 3 → Fin 3 → D) (eq : v = ⇑b)
      (h : ∀ i l, H.h (v i) (v l) = j (G.val i l)) (δ : H.special j v →* A),
      (∀ y, inFrame H j v b eq y ∈ L ↔ δ y ∈ U) →
      ∃ e : lattice δ U ≃* L, ∀ y, (e y).val = inFrame H j v b eq y.val from
    aux z.vectors (basis_vectors z) gram d level
  intro v eq h δ
  subst v
  exact S.lattices i (fun τ => (hd τ).1) (GeneralLinearGroup.det_ne_zero G)
    H j b (fun x => (Q.quad_conj x).symm) h δ U

variable [Finite I] [IsTopologicalGroup A] [TotallyDisconnectedSpace A] [T2Space A]
    (w : Factor (Split ℚ_[t] I) A) (inc : Continuous w.incl) (pr : Continuous w.proj)
    (V : OpenSubgroup A) (Y : I → Mat ℚ_[t])


/-- The geometric input at the levels cut out by shrinking away from t. -/
structure SurfaceData (k : Type) [Field k] (d : specialGroup z →* A)
    (w : Factor (Split ℚ_[t] I) A) (inc : Continuous w.incl) (pr : Continuous w.proj)
    (q : ℕ) (Y : I → Mat ℚ_[t]) where
  V : OpenSubgroup A
  compact : IsCompact (V : Set A)
  G : GL (Fin 3) E
  gram : ∀ i j, (Q.hermitian u).h (z.vectors i) (z.vectors j) = Q.quad (G.val i j)
  σ : I → E →+* ℚ_[t]
  C : I → GL (Fin 3) ℚ_[t]
  L : Subgroup (Pairs E)
  [fg : Group.FG L]
  arithmetic : ComponentGroup G.val L q σ C
  level : ∀ y, frameInclusion z y ∈ L ↔ d y ∈ initial w V q Y inc pr
  geometry : ∀ N : OpenNormalSubgroup V.toSubgroup,
    let U := Levels.cut (away_continuous w inc pr V q Y) N
    Nonempty (BallCohomology k d U (frameInclusion z)
      ((lattice d U).map (frameInclusion z))
      (w.incl.comp (splitMap (PadicInt.subring t) t (2*q) Y)))

variable {w inc pr Y}

theorem SurfaceData.cohomology [IsAlgClosed k] (D₀ : SurfaceData z k d w inc pr q Y)
    (i : I) (tk : (t:k) ≠ 0) (hd : Q.definite) :
    Cohomology k d (w.incl.comp (splitMap (PadicInt.subring t) t (2*q) Y)) := by
  obtain @⟨V,cp,G,gram,σ,C,L,fg,S,level,geom⟩ := D₀
  have : CompactSpace V.toSubgroup := isCompact_iff_compactSpace.mp cp
  obtain ⟨e,he⟩ := frame_lattice z gram S i hd level
  obtain ⟨b,compat,eq⟩ := induced_away (awayMap w V q Y inc pr) level e he
  refine frame_tower z tk gram S i hd (initial_compact w inc pr V q Y tk cp)
    level (away_continuous w inc pr V q Y) (away_kernel w inc pr V q Y) b compat ?_
  intro N
  rw [eq (away_continuous w inc pr V q Y) N]
  exact geom N

end
end ACSP.Picard.Sim
