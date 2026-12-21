import ACSP.PlaneRestrictions

/-!
# All characters are invariant under the specified arithmetic inputs

Choose the norm-one element after the local models. Use the same
rational reflection at both auxiliary primes. The two lifts come
from the rational prime n viewed in its own completion.
-/
namespace ACSP.OddDivision
open Hermitian Hermitian.QuaternionModel Matrix Detection Sp Picard Kernel Depth Topology Filter
attribute [local instance] Kernel.conjugation Kernel.conjugation_continuous
noncomputable section

variable {F D K A G T : Type} [Field F] [NumberField F] [DivisionRing D] [StarRing D]
    [Algebra F D] [Field K] [NormedDivisionRing A] [StarRing A] [Algebra K A]
    [Group G] [TopologicalSpace G] [Group T] [TopologicalSpace T]
    {B : QuaternionModel F D} {d : Fin 3 → Fˣ} {r : Ramified B K A}
    {t ℓ : ℕ} [Fact t.Prime] [Fact ℓ.Prime]
    {v : (F →ₐ[ℚ] ℚ_[t]) → Place B ℚ_[t]} {f : PlaneFactors r d v G T}

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* G} {j : (B.hermitian d).group →* E} [CharZero D]
    {m n : ℕ} [Fact m.Prime] [Fact n.Prime]

variable {x : Place B ℚ_[n]} {w : Place B ℚ_[m]}
    {params : Parameters (Coeff ℓ) t} {M : LocalModels ℓ params}
    [CharZero K] [CharZero A] [IsUltrametricDist A] [NormedStarGroup A]
    [IsTopologicalGroup G] [TotallyDisconnectedSpace E] [T2Space E] [CompactSpace p.ker]
    [Group.IsPerfect (r.group d)] [IsSimpleGroup (r.group d ⧸ Subgroup.center (r.group d))]

theorem plane_characters (h₁ : d 1 = 1) (h₂ : d 2 = 1) (norms : SumOfNorms D)
    (large : 3 < t) (ne : ℓ ≠ t)
    (onto : Function.Surjective p) (op : IsOpenMap p) (proper : IsProperMap p)
    (dense : DenseRange j) (U : Subgroup G) (cp : IsCompact (U : Set G))
    (small : (U : Set G) ∈ 𝓝 1)
    (a : AuxiliaryFactor p j w) (b : AuxiliaryFactor p j x)
    (aw : ∀ i g, (f.split i).proj (a.incl g) = 1) (ad : ∀ g, f.div.proj (a.incl g) = 1)
    (central : ∀ i, Centrality p.ker p (f.split i).incl.range)
    (centralR : Centrality p.ker p f.div.incl.range)
    (definite : DefiniteInput f M) (H : CoordinateInput f b definite.Δ)
    (L : UnitaryInput f.atSplit b ℓ) : ∀ y : X E p.ker (Coeff ℓ), y = 0 := by
  have : Group.IsPerfect (SpecialLinearGroup (Fin 2) ℚ_[t]) := SplitSL.perfect
  have : IsSimpleGroup (SpecialLinearGroup (Fin 2) ℚ_[t] ⧸
      Subgroup.center (SpecialLinearGroup (Fin 2) ℚ_[t])) := axis_simple
  obtain ⟨u,nu,hu⟩ := small_norm_one r.model.comm r.model.nontriv
    (Nat.cast_ne_zero.mpr r.prime.ne_zero) r.decay
  let d₀ := f.plane M definite ne u nu hu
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
  obtain ⟨h,l,torusH,torusL,hh,hl⟩ := auxiliary_tori (v := b.toFactor) onto sv z nz (padic_lim n)
  have inside : p h ∈ (H.η.comp H.loc.incl).range := by
    rw [H.image,hh]
    exact ⟨_,x.coordinate_mem d z,rfl⟩
  have emb : IsEmbedding (b.incl.comp (specialLevi (Fin 3) ℚ_[n])) :=
    b.emb.comp embedding_specialLevi
  have : NeBot (𝓝[≠] (0 : ℚ_[t] × (ℚ_[t] × ℚ_[t]))) := by
    have tend : Tendsto (fun i : ℕ => ((t : ℚ_[t])^i,(0 : ℚ_[t] × ℚ_[t]))) atTop
        (𝓝[≠] (0 : ℚ_[t] × (ℚ_[t] × ℚ_[t]))) := by
      apply tendsto_inf.mpr
      refine ⟨(padic_lim t).prodMk_nhds tendsto_const_nhds,tendsto_principal.mpr ?_⟩
      exact Eventually.of_forall fun i e => pow_ne_zero i (padic_nz t) (congrArg Prod.fst e)
    exact tend.neBot
  have : Fact d₀.t.Prime := inferInstanceAs (Fact t.Prime)
  have : NeZero (2 : ZMod d₀.t) := two_invertible (t := t) large
  exact d₀.from_geometry onto op H.ct H.square f.split f.div (fun _ => rfl) rfl
    f.cont f.ct f.part f.partR f.sd f.ds central centralR H.rational dense proper
    ref torusH torusL aw ad U cp small b.cont H.onto H.loc H.compat H.emb inside
    (H.axes h₁ h₂ norms) L.onto L.op L.ct L.square L.proper (r := PadicInt.toZMod (p := t)) params.cond L.bases L.loc L.compat
    _ emb hl (fun V oV one => family_at h₁ h₂ L.projection (L.nearby h₁ h₂ V oV one)) L.tower

end
end ACSP.OddDivision
