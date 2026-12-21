import ACSP.PrescribedNorm

/-!
# The quadratic parameter in Lemma 4.13

Here a(β) is the unit of the global field given by −Q nr(β). The
comparison at a split place identifies the valuation of a(β) with
that of the determinant times the image of −Q. No density statement
for the given set of places beyond positive upper density is used.
-/
namespace ACSP.Quadratic
open Filter Topology Matrix
noncomputable section
variable {D A K F R J : Type} [DivisionRing D] [TopologicalSpace A]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Field F]

structure SplitNorm (r : D → A) (a : Dˣ → Fˣ) (v : Fˣ →* Multiplicative ℤ) where
  P : Type
  [field : NontriviallyNormedField P]
  [zero : CharZero P]
  [complete : CompleteSpace P]
  s : D →+* Matrix (Fin 2) (Fin 2) P
  dense : DenseRange fun y => (r y,s y)
  c : Pˣ
  π : Pˣ
  w : Pˣ →* Multiplicative ℤ
  one : (w π).toAdd = 1
  compat : ∀ β : Dˣ, ∃ z : Pˣ, (z:P) = c * (s β).det ∧ v (a β) = w z

attribute [instance] SplitNorm.field SplitNorm.zero SplitNorm.complete

theorem parameter [Infinite R] {C : Counting J} {S : Set J} (pos : C.Positive S)
    (r : D → A) (N : A → K) {U : Set A} {x : A} (near : U ∈ 𝓝 x)
    (ct : ContinuousAt N x) (nz : N x ≠ 0)
    (a : Dˣ → Fˣ) (v : R → Fˣ →* Multiplicative ℤ)
    (finite : ∀ b : Fˣ, ∀ᶠ q in cofinite, v q b = 1)
    (split : ∀ᶠ q in cofinite, Nonempty (SplitNorm r a (v q)))
    (inert : Fˣ → Set J) (good : Dˣ → Set J) (cof : ∀ β, (good β)ᶜ.Finite)
    (chebotarev : ∀ {I : Type} (b : I → Fˣ) (L : Finset I), Independent b L →
      ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, C.count n {j | ∀ i ∈ L, j ∉ inert (b i)}
        ≤ ((1/2 : ℝ)^L.card + η) * C.total n) :
    ∃ β : Dˣ, Admissible r N U x β ∧ C.Positive (S ∩ inert (a β) ∩ good β) := by
  let I := {β : Dˣ // Admissible r N U x β}
  let b : I → Fˣ := fun β => a β.val
  have choose : ∀ᶠ q in cofinite, ∃ i, ¬Even (v q (b i)).toAdd := by
    filter_upwards [split] with q hq
    obtain ⟨d⟩ := hq
    obtain ⟨β,hβ,odd⟩ := prescribe r N near ct nz d.s d.dense d.c d.π d.w d.one a (v q) d.compat
    exact ⟨⟨β,hβ⟩,odd⟩
  obtain ⟨i,hi⟩ := select pos b v (fun i => finite (b i)) choose (inert ∘ b)
    (fun i => good i.val) (fun i => cof i.val) (chebotarev b)
  exact ⟨i.val,i.property,hi⟩

end
end ACSP.Quadratic
