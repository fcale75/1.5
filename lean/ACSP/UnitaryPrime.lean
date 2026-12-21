import ACSP.PlaneRestrictions
import ACSP.FirstPlace

/-!
# The first rank exclusion without any division place

Use the rational point reflection and the split torus in the unitary
subgroup. The local factors and the actual family of special unitary
groups are the same in all ramification cases.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp Picard Kernel Depth Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D G : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D]
    [Group G] [TopologicalSpace G]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ}
    {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {S : SplitPlaces v G}

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* G} {j : (B.hermitian d).group →* E} [CharZero D]
    {m n : ℕ} [Fact m.Prime] [Fact n.Prime]

variable {x : Place B ℚ_[n]} {w : Place B ℚ_[m]}
    {params : Parameters (Coeff ℓ) t}
    [IsTopologicalGroup G] [TotallyDisconnectedSpace E] [CompactSpace p.ker]


def SplitPlaces.firstPlace (S : SplitPlaces v G) (ne : ℓ ≠ t)
    (central : ∀ i, Centrality p.ker p (S.split i).incl.range)
    (W : WeilInput ℓ params) : Line.FirstPlace p ℓ where
  t := t
  ne := ne
  I := F →ₐ[ℚ] ℚ_[t]
  D := S.split
  apart := S.disjoint
  ct := S.cont
  cd := S.part
  central := central
  d := params
  weil := W

set_option maxHeartbeats 1500000 in
theorem SplitPlaces.excludes (S : SplitPlaces v G) (h₁ : d 1 = 1) (h₂ : d 2 = 1)
    (large : 3 < t) (ne : ℓ ≠ t)
    (onto : Function.Surjective p) (op : IsOpenMap p) (proper : IsProperMap p)
    (dense : DenseRange j) (U : Subgroup G) (cp : IsCompact (U : Set G))
    (small : (U : Set G) ∈ 𝓝 1)
    (a : AuxiliaryFactor p j w) (b : AuxiliaryFactor p j x)
    (aw : ∀ i g, (S.split i).proj (a.incl g) = 1)
    (central : ∀ i, Centrality p.ker p (S.split i).incl.range)
    (W : WeilInput ℓ params) (L : UnitaryInput S b ℓ) :
    (S.firstPlace ne central W).Excludes onto := by
  let s := j (B.basePoint d)
  have sw : a.proj (p s) = twoSigns ℚ_[m] :=
    (a.atRational _).trans (w.rational_point d)
  have sv : b.proj (p s) = twoSigns ℚ_[n] :=
    (b.atRational _).trans (x.rational_point d)
  have ref : SplitReflection p a.toFactor b.toFactor s :=
    reflection_at a.central b.central b.emb.continuous sw
  let z := Units.mk0 (n : ℚ_[n]) (padic_nz n)
  have nz : z.val ≠ 1 := by
    intro h
    have g : ‖z.val‖ < 1 := Padic.norm_p_lt_one
    rw [h,norm_one] at g
    exact lt_irrefl _ g
  obtain ⟨_,l,_,torusL,_,hl⟩ := auxiliary_tori (v := b.toFactor) onto sv z nz (padic_lim n)
  have emb : IsEmbedding (b.incl.comp (specialLevi (Fin 3) ℚ_[n])) :=
    b.emb.comp embedding_specialLevi
  let _ := params.D.compact
  let _ : CompactSpace (PadicInt.subring t) := params.D.compact
  let _ := two_invertible large
  let I := F →ₐ[ℚ] ℚ_[t]
  have : Group.IsPerfect (SpecialLinearGroup (Fin 3) ℚ_[n]) := SplitSL.perfect
  have compact (m : ℕ) : CompactSpace (Standard params.D.O I t m) := standard_compact
  have disc (m : ℕ) : TotallyDisconnectedSpace (Standard params.D.O I t m) := standard_disconnected
  have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[m]) := Sp.perfect
  have : Group.IsPerfect (GroupSp (Fin 3) ℚ_[n]) := Sp.perfect
  have : IsSimpleGroup (GroupSp (Fin 3) ℚ_[m] ⧸ Subgroup.center (GroupSp (Fin 3) ℚ_[m])) :=
    Sp.simple
  have := a.toFactor.normal
  have := b.toFactor.normal
  have := Group.IsPerfect.range a.incl
  have := Group.IsPerfect.range b.incl
  have := a.toFactor.simple
  obtain ⟨y,proj,gen⟩ := ref.generates torusL
  refine S.J.from_geometry (L := Standard params.D.O I t) onto op L.onto L.op L.ct L.square L.proper
    params.cond params.D.valuation (padic_nz t) (S.firstPlace ne central W).nonzero
    (padic_lim t) (fun m => standard params.D.O I t m)
    (fun i => Admissible params.D.O t (L.bases i)) dense proper ref.centralW ref.centralV
    s _ ref.noncentral (a.toFactor.conjugates (p s)) l y proj torusL.comm gen U cp L.loc ?_
    (standard_full _ _ (padic_nz t)) ?_
  · intro V opV one depth Y units
    refine FamilyPosition.geometry ?_ b.cont L.square L.compat emb
      (LocalPower.specialLinear ℚ_[n] (Fin 3)) hl small
    exact (family_at h₁ h₂ L.projection (L.nearby h₁ h₂ V opV one)).mono fun _ pos =>
      position_at_level _ _ S.J S.split (fun _ => rfl) a.toFactor aw pos depth Y units
  rintro i k _ ⟨σ,hσ,Y,units,rfl⟩
  exact L.tower i σ hσ k Y units

end
end ACSP.OddDivision
