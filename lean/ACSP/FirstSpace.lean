import ACSP.TranslationDifference
import ACSP.BallDensity

/-!
# The first simple module of Lemma 4.13

Use a fixed auxiliary split place for all differences and discard
that place from the set of ball relations. Every vector in the
resulting simple space satisfies the same relations at each retained
place. The parameter varies only with the place.
-/
namespace ACSP.Balls
open ClassSet Weil Filter Sp Sp.Line
noncomputable section
variable {T G K k : Type} [Group T] [Group G] [Group K] [Field k]
    [TopologicalSpace T] [IsTopologicalGroup T] [TopologicalSpace K] [CompactSpace K]
    {Δ : Subgroup T} {b : T → k} {i : G →* T} {j : K →* T}

theorem simple_functions [Group.IsPerfect G] (compact : CompactClasses Δ)
    (cont : Continuous j) (strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g})
    (comm : ∀ g h, Commute (i g) (j h)) {U : Submodule k (T → k)}
    (su : Stable (action k j) U) (si : Stable (action k i) U)
    (hb : b ∈ functions k Δ) (var : Varies b) (bu : b ∈ U) :
    ∃ W ≤ functions k Δ ⊓ U, SimpleSpace (action k j) W := by
  have st : Stable (action k j) (functions k Δ ⊓ U) :=
    fun h y hy => ⟨translate hy.1 _,su h y hy.2⟩
  refine minimal_functions st ⟨hb,bu⟩ var (orbit_lc compact hb cont).range_finite ?_
  intro f hf vf
  obtain ⟨g,hg⟩ := moving_difference hf.1 vf strong
  refine ⟨(right k (i g)).toLinearMap - LinearMap.id,hg,?_,?_,?_⟩
  · intro y hy
    exact Submodule.sub_mem _ ⟨translate hy.1 _,si g y hy.2⟩ hy
  · intro h y
    funext x
    change y (x*j h*i g) - y (x*j h) = y (x*i g*j h) - y (x*j h)
    rw [mul_assoc,mul_assoc,(comm g h).eq]
  · intro y hy
    funext x
    exact sub_eq_zero.mpr (by_contra fun ne => hy ⟨x*i g,x,ne⟩)

variable {J : Type} {P : J → Type} [∀ q, NontriviallyNormedField (P q)]
    [∀ q, CharZero (P q)] [∀ q, ProperSpace (P q)]
    [∀ q, TotallyDisconnectedSpace (P q)] {C : Counting J}

theorem first_space [Group.IsPerfect G] (compact : CompactClasses Δ)
    (cont : Continuous j) (strong : Dense {t : T | ∃ δ ∈ Δ, ∃ g, t = δ * i g})
    (comm : ∀ g h, Commute (i g) (j h))
    (D : ∀ q, Local k T (P q))
    (away : ∀ᶠ q in cofinite, (∀ g l, Commute ((D q).i l) (i g)) ∧
      (∀ h l, Commute ((D q).i l) (j h)))
    (hb : b ∈ functions k Δ) (var : Varies b)
    (pos : C.Positive {q | ∃ U, UnitBall (D q).i (D q).a (D q).axis (D q).d (D q).cl U ∧ b ∈ U}) :
    ∃ W ≤ functions k Δ, SimpleSpace (action k j) W ∧
      C.Positive {q | ∃ U, UnitBall (D q).i (D q).a (D q).axis (D q).d (D q).cl U ∧ W ≤ U} := by
  classical
  let S := {q | ∃ U, UnitBall (D q).i (D q).a (D q).axis (D q).d (D q).cl U ∧ b ∈ U} ∩
    {q | (∀ g l, Commute ((D q).i l) (i g)) ∧ (∀ h l, Commute ((D q).i l) (j h))}
  have many : C.Positive S := pos.cofinite (mem_cofinite.mp away)
  choose U ball mem using fun q : S => q.property.1
  have tr (q : S) (t : T) (ct : ∀ l, Commute ((D q.val).i l) t)
      (y : T → k) (hy : y ∈ U q) : right k t y ∈ U q := by
    obtain ⟨_,_,_,_,_,e⟩ := ball q
    rw [e] at hy ⊢
    exact relations_translate hy ct
  have sj : Stable (action k j) (⨅ q, U q) := by
    intro h y hy
    exact (Submodule.mem_iInf U).mpr fun q =>
      tr q _ (q.property.2.2 h) _ ((Submodule.mem_iInf U).mp hy q)
  have si : Stable (action k i) (⨅ q, U q) := by
    intro g y hy
    exact (Submodule.mem_iInf U).mpr fun q =>
      tr q _ (q.property.2.1 g) _ ((Submodule.mem_iInf U).mp hy q)
  obtain ⟨W,le,sm⟩ := simple_functions compact cont strong comm sj si hb var
    ((Submodule.mem_iInf U).mpr mem)
  have hit : ∃ᶠ q in C.full, q ∈ S := C.frequently.mpr many
  refine ⟨W,le.trans inf_le_left,sm,C.frequently.mp (hit.mono ?_)⟩
  intro q hq
  exact ⟨U ⟨q,hq⟩,ball ⟨q,hq⟩,le.trans (inf_le_right.trans (iInf_le U ⟨q,hq⟩))⟩

end
end ACSP.Balls
