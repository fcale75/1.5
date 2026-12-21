import ACSP.SplitClassical
import ACSP.DefiniteLevels
import ACSP.SplitParameters
import ACSP.SpecialPerfect

/-!
# The unary test at an arbitrary second odd split place

F is the field at the first place, where the Weil model is given.
P is the field at the second place, where we compare two cosets.
-/
namespace ACSP.Sp.ThreeVariables
open ClassSet Line Generation Filter Topology Axis
noncomputable section
variable {F P k : Type} [Field F] [Field P] [Field k] [CharP k 2]
    [TopologicalSpace F] [IsTopologicalRing F] [CharZero F] [LocallyCompactSpace F]
    [T2Space F] [TotallyDisconnectedSpace F] [NeBot (𝓝[≠] (0 : F))]
    {φ : F → kˣ} {c : F} (M : ThreeVariables φ c)
    {ι : SL F →* GroupSp (Fin 3) F}
    {A T N : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [Group T] [TopologicalSpace T] [IsTopologicalGroup T] [CommGroup N]
    {ν : A →* N} {Γ : Subgroup A} {Δ : Subgroup T} {e : T →* A}
    {i : SL F →* T} {j : SL P →* T} {ε : A → Bool} {d : Fˣ}
    {C : NormKernel ν Γ Δ e} {ψ : P → kˣ} {t : ℕ} {O : Subring P}
    [TopologicalSpace P] [IsTopologicalRing P] [T2Space P] [TotallyDisconnectedSpace P]
    {a b q s : P} {v : k} {u : SL P}

omit [CharP k 2] in
theorem generates (D : CharacterData φ) (nc : c ≠ 0) (act : ActsOnPair 2 ι)
    (cl : IsClopen (D.O : Set F)) (ns : ¬IsSquare d.val) :
    let _ := D.compact
    Cyclic (M.unary D nc act) (ball k D.O cl) := by
  let _ := D.compact
  let y := ball k D.O cl
  have gen : Cyclic (twists (M.unary D nc act) (signs d) false) y := by
    apply ball_cyclic (M.marked D nc act d ns) y false (mul_ne_zero one_ne_zero nc)
      (fun f => f.property.1) (fun f => f.property.2.2.1)
      ((ball_on D.O cl D.O.zero_mem).trans_ne one_ne_zero)
    intro r nr
    let z := Line.diag (Units.mk0 r nr)
    refine ⟨(signs d false).symm z,1,one_ne_zero,fun x => ?_⟩
    change (M.unary D nc act (signs d false ((signs d false).symm z)) y).val x =
      1 * y.val (r*x)
    rw [MulEquiv.apply_symm_apply,one_mul]
    exact M.unary_diag D nc act _ _ _
  apply top_unique
  rw [← show Submodule.span k (Set.range (fun g =>
    twists (M.unary D nc act) (signs d) false g y)) = ⊤ from gen]
  apply Submodule.span_mono
  rintro _ ⟨g,rfl⟩
  exact ⟨signs d false g,rfl⟩

theorem second_unary (D : CharacterData φ) [IsLocalRing D.O] (nc : c ≠ 0)
    (act : ActsOnPair 2 ι) (cl : IsClopen (D.O : Set F)) (triv : ∀ x ∈ D.O, φ x = 1)
    (half : (2:F)⁻¹ ∈ D.O) (ns : ¬IsSquare d.val)
    (ap : Approximation e i Δ Γ) (sgn : Sign e Γ ε)
    (L : SplitLevels D.O C i (Units.mk0 c nc) d ε)
    (arith : ∀ U ∈ L.good, Nonempty (SplitClassical k e i j O t Γ U.toSubgroup ε))
    (cj : Continuous j) (lc : IsLocallyConstant ψ) (tk : (t:k) ≠ 0)
    (lt : Tendsto (fun n : ℕ => (t:P)^n) atTop (𝓝 0))
    [CompactSpace O] (B : Line.Level O ψ a b q s) (small : ∃ w ∈ O, q = (t:P)*w)
    (test : meets O ψ a b q s t v) (nv : v ≠ 0) (ne : v ≠ 1)
    (hu : Value ψ (integralRing O) q s (Line.dual a b) u v) :
    UnaryExclusion Δ i (j ∘ B.kernel.subtype) (j u) v (M.unary D nc act) := by
  have : Group.IsPerfect (SL F) := SplitSL.perfect
  have : IsSimpleGroup (SL F ⧸ Subgroup.center (SL F)) := OddDivision.axis_simple
  have := B.compact lc
  have := B.disconnected
  let _ := D.compact
  let y := ball k D.O cl
  have supp (x : F) (h : y.val x ≠ 0) : x ∈ D.O :=
    by_contra fun off => h (ball_off D.O cl off)
  exact split_unary (M.marked D nc act d ns) ap sgn
    (L.cosets ap arith cj B test nv hu) (B.orders lc t tk small lt)
    (M.generates D nc act cl ns)
    (M.spherical (c := Units.mk0 c nc) D act triv half y supp (ball_period D.O cl)) ne

theorem split_tests {I : Type} {coeff : I → F} (W : ∀ l, ThreeVariables φ (coeff l))
    (D : CharacterData φ) [IsLocalRing D.O] (nc : ∀ l, coeff l ≠ 0)
    (act : ActsOnPair 2 ι) (cl : IsClopen (D.O : Set F)) (triv : ∀ x ∈ D.O, φ x = 1)
    (half : (2:F)⁻¹ ∈ D.O) (nsq : ¬IsSquare d.val)
    (ap : Approximation e i Δ Γ) (sgn : Sign e Γ ε)
    (L : ∀ l, SplitLevels D.O C i (Units.mk0 (coeff l) (nc l)) d ε)
    [ContinuousInv₀ P] [NeZero (2:P)] (E : CharacterData ψ) (op : (E.O : Set P) ∈ 𝓝 0)
    (arith : ∀ l, ∀ U ∈ (L l).good, Nonempty (SplitClassical k e i j E.O t Γ U.toSubgroup ε))
    (cj : Continuous j) (tk : (t:k) ≠ 0) (nt : (t:P) ≠ 0)
    (lt : Tendsto (fun n : ℕ => (t:P)^n) atTop (𝓝 0)) :
    SplitTests Δ i j ψ (fun l => (W l).unary D (nc l) act) := by
  intro x y hx hy
  obtain ⟨z,nz⟩ := E.nt
  have nv : (ψ z : k) ≠ 1 := fun h => nz (Units.ext h)
  let _ := E.compact
  obtain ⟨s,ns,good⟩ := all_lattices op E.valuation E.add E.lc nt lt hx hy z
  let r := fun n : ℕ => Units.mk0 ((t:P)^n) (pow_ne_zero n nt)
  have lim : Tendsto (fun n => s * (r n).val^2) atTop (𝓝 0) := by
    simpa only [zero_pow (show 2 ≠ (0:ℕ) by decide),mul_zero] using!
      (lt.pow 2).const_mul s
  refine ⟨s,r,integralRing E.O,ns,lt,compact_ring _,?_⟩
  filter_upwards [good _ lim] with n hn
  obtain ⟨B,small,test⟩ := hn
  obtain ⟨u,_,hu⟩ := test 1
  exact ⟨B.kernel,B.kernel.subtype,u,ψ z,nv,fun g => g.property,hu,fun l =>
    (W l).second_unary D (nc l) act cl triv half nsq ap sgn (L l) (arith l) cj
      E.lc tk lt B small test (ψ z).ne_zero nv hu⟩

end
end ACSP.Sp.ThreeVariables
