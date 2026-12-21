import ACSP.NeighborOrbit

/-!
# Incompatible valuations for the same nonzero frequency

The determinant of a level element need only have even valuation.
This permits all central scalars at the chosen place.
-/
namespace ACSP.Balls.SplitCoordinate
open ClassSet Sp.Line Multiplicative Frequency Filter Topology
noncomputable section
variable {P A T k : Type} [Field P] [Group A] [Group T] [Field k]
    {e : T →* A} {i : SL P →* T} {O : Subring P} {Γ U : Subgroup A}
    {z : T → k} {x : A → k} {ψ : P → kˣ}
    [TopologicalSpace T] [TopologicalSpace A] [IsTopologicalGroup A]
    [TopologicalSpace P] [IsTopologicalRing P] {Δ : Subgroup T}
    (C : SplitCoordinate e i O)

theorem term (ap : Approximation e i Δ Γ) (ex : Extends e Γ U z x)
    (op : IsOpen (U : Set A)) (cont : Continuous (fun r : P => e (i (n r))))
    (level : ∀ u ∈ U, Even (C.ord u)) (spec : EvenSpectrum i ψ O z)
    {l : P} (nl : l ≠ 0) {L : (Multiplicative P → k) →ₗ[k] k} (test : Test ψ l L)
    {a h : A} (nz : L (along (e.comp i) a h x) ≠ 0) :
    Even (C.v l) ↔ Even (C.ord h) := by
  rcases C.orbit ap ex a h with eq|⟨u,hu,t,g,eq⟩
  · exact (nz (by rw [eq,map_zero])).elim
  rw [eq] at nz
  have nc := C.nd (u*h⁻¹)
  have ev := spec.rescale test nc (sample_smooth ex op cont t _) nz
  have par := ev.even (div_ne_zero nl nc) C.v C.mul C.unit
  have w := C.mul _ _ (div_ne_zero nl nc) nc
  rw [div_mul_cancel₀ _ nc] at w
  change C.v l = _ + C.ord (u*h⁻¹) at w
  rw [w,C.ord_mul,C.ord_inv,← sub_eq_add_neg,Int.even_add,Int.even_sub]
  simp only [par,level u hu,true_iff]

omit [TopologicalSpace T] [TopologicalSpace A] [IsTopologicalGroup A]
  [TopologicalSpace P] [IsTopologicalRing P] in
theorem along_sum (a : A) (g : SL P) (S : Finset A) (x : A → k) :
    along (e.comp i) a (e (i g)) (neighbors k S x) =
    ∑ h ∈ S, along (e.comp i) a (e (i g)*h) x := by
  funext r
  simp [along,neighbors,Finset.sum_apply,mul_assoc]

theorem sum_term (ap : Approximation e i Δ Γ) (ex : Extends e Γ U z x)
    (op : IsOpen (U : Set A)) (cont : Continuous (fun r : P => e (i (n r))))
    (level : ∀ u ∈ U, Even (C.ord u)) (spec : EvenSpectrum i ψ O z)
    {l : P} (nl : l ≠ 0) {L : (Multiplicative P → k) →ₗ[k] k} (test : Test ψ l L)
    {a : A} {g : SL P} {S : Finset A}
    (nz : L (along (e.comp i) a (e (i g)) (neighbors k S x)) ≠ 0) :
    ∃ h ∈ S, Even (C.v l) ↔ Even (C.ord h) := by
  rw [along_sum,map_sum] at nz
  obtain ⟨h,hh,ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have eq := C.term ap ex op cont level spec nl test ne
  rw [C.ord_mul,C.ord_local,zero_add] at eq
  exact ⟨h,hh,eq⟩

theorem along_fixed [IsAlgClosed k] (D : Sp.CharacterData ψ)
    (ap : Approximation e i Δ Γ) (ex : Extends e Γ U z x)
    (op : IsOpen (U : Set A)) (cont : Continuous (fun r : P => e (i (n r))))
    (level : ∀ u ∈ U, Even (C.ord u)) (spec : EvenSpectrum i ψ O z)
    {m : ℕ} (mk : (m:k) ≠ 0) (lim : Tendsto (fun j : ℕ => (m:P)^j) atTop (𝓝 0))
    {S R : Finset A} (odd : ∀ h ∈ S, ¬Even (C.ord h)) (even : ∀ h ∈ R, Even (C.ord h))
    (same : neighbors k S x = neighbors k R x) (a : A) (g : SL P) (r : P) :
    neighbors k S x (a * e (i (n r)) * e (i g)) = neighbors k S x (a * e (i g)) := by
  let y := along (e.comp i) a (e (i g)) (neighbors k S x)
  have sm : y ∈ smoothPart (shifts P k) := by
    unfold y
    rw [along_sum]
    exact Submodule.sum_mem _ (fun h _ => along_smooth ex op cont a _)
  have one : y 1 = neighbors k S x (a * e (i g)) := by
    change neighbors k S x (a * e (i (unipotent P 1)) * e (i g)) = _
    rw [map_one,map_one,map_one,mul_one]
  by_contra bad
  have ne : y (ofAdd r) ≠ y 1 := by rw [one]; exact bad
  obtain ⟨l,nl,L,test,nz⟩ := line_test D mk lim sm ne
  unfold y at nz
  obtain ⟨h,hh,e1⟩ := C.sum_term ap ex op cont level spec nl test nz
  rw [same] at nz
  obtain ⟨d,hd,e2⟩ := C.sum_term ap ex op cont level spec nl test nz
  exact odd h hh (e1.mp (e2.mpr (even d hd)))

end
end ACSP.Balls.SplitCoordinate
