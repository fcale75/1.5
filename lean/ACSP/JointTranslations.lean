import ACSP.LayerCommuting

/-! # A Hecke basis with integral eigenvalues for the extra finite translations -/
namespace ACSP.ClassSet
open Module OddDivision
noncomputable section
variable {A J Q K : Type} [Group A] [NormedField K] [IsUltrametricDist K] [CharZero K]
    [IsAlgClosed K] {Γ U : Subgroup A} [Finite (Classes Γ U)]
    (S : Q → Finset A) (t : J → A)
    (reps : ∀ q, Representatives U (S q))
    (comm : Pairwise (fun q r => Commute (hecke K Γ U (S q)) (hecke K Γ U (S r))))
    (ss : ∀ q, End.IsSemisimple (hecke K Γ U (S q)))
    (norm : ∀ j, t j ∈ Subgroup.normalizer (U : Set A))
    (fin : ∀ j, IsOfFinOrder (translate K Γ U (t j)))
    (ab : ∀ i j, Commute (translate K Γ U (t i)) (translate K Γ U (t j)))
    (apart : ∀ q, ∀ d ∈ S q, ∀ j, Commute d (t j))

include reps comm ss norm fin ab apart in
theorem joint_translations :
    ∃ (I : Type) (B : Basis I K (Classes Γ U → K)) (χ : I → Q → K)
      (lam : I → J → order K),
      (∀ i q, hecke K Γ U (S q) (B i) = χ i q • B i) ∧
      (∀ i j, translate K Γ U (t j) (B i) = (lam i j).val • B i) := by
  let T : Q ⊕ J → End K (Classes Γ U → K) :=
    Sum.elim (fun q => hecke K Γ U (S q)) (fun j => translate K Γ U (t j))
  have cross (q : Q) (j : J) : Commute (T (.inl q)) (T (.inr j)) :=
    LinearMap.ext (commute_class (reps q) (norm j) (fun d hd => (apart q d hd j).eq))
  have commute : Pairwise (fun i j => Commute (T i) (T j)) := by
    rintro (q|i) (r|j) ne
    · exact comm (fun e => ne (congrArg Sum.inl e))
    · exact cross q j
    · exact (cross r i).symm
    · exact ab i j
  have sem : ∀ i, (T i).IsSemisimple := by
    rintro (q|i)
    · exact ss q
    · exact Balls.semisimple_of_order _ (fin i)
  let W := {x : Classes Γ U → K | x ≠ 0 ∧ ∃ χ : Q ⊕ J → K, ∀ i, T i x = χ i • x}
  have span : Submodule.span K W = ⊤ := Weighted.span T commute sem
  obtain ⟨I,f,_,sp,ind⟩ := exists_linearIndependent' K (Subtype.val : W → Classes Γ U → K)
  rw [Subtype.range_val,span] at sp
  let B := Basis.mk ind sp.ge
  have ev (i : I) : ∃ χ : Q ⊕ J → K, ∀ j, T j (B i) = χ j • B i := by
    rw [show B i = (f i).val from Basis.mk_apply _ _ _]
    exact (f i).property.2
  choose χ eigen using ev
  exact ⟨I,B,fun i q => χ i (.inl q),fun i j => ⟨χ i (.inr j),
    Balls.integral_eigenvalue (fin j) (B.ne_zero i) (eigen i (.inr j))⟩,
    fun i q => eigen i (.inl q),fun i j => eigen i (.inr j)⟩

end
end ACSP.ClassSet

