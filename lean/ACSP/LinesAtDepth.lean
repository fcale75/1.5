import ACSP.ClassicalLevel

/-!
# The same quadratic extension for all sufficiently large depths

A single set of inert primes of positive upper density suffices.
The lower bound depends on that set, independently of the level
of the definite class set. We retain the actual index of the
characteristic-zero form for the local comparison at two.
-/
namespace ACSP.Balls
open ClassSet Sp.Line Matrix OddDivision Picard Filter TwoLines
open scoped Matrix
noncomputable section
variable {A T k G Q J K N : Type} [Group A] [Group T] [Field k] [Group G] [Group K]
    [CommGroup N] [TopologicalSpace G] [TopologicalSpace T] [TopologicalSpace A]
    [IsTopologicalGroup A] {Δ : Subgroup T} {Γ : Subgroup A} {e : T →* A}
    {frob : Q → G} {ν : A →* N}
    {P : Q → Type} [∀ q, NontriviallyNormedField (P q)] [∀ q, CharZero (P q)]
    [∀ q, ProperSpace (P q)] [∀ q, TotallyDisconnectedSpace (P q)]
    {Y : J → Type} [∀ l, Group (Y l)]
variable {W Z : Submodule k (T → k)} {j : K →* T} {supp : Subgroup T}
    {v : J → OddPlace T k Δ} {m : J → ℕ} {z : T → k} {t : J}
    {D : ∀ q, Local k T (P q)} {good : Set Q} {R : Subgroup G}
    {loc : ∀ l, Y l →* G} {wild : ∀ l, Subgroup (Y l)}


structure LinesAt (F : ClassicalLevel e ν Γ Δ v t m z frob D good R loc wild)
    (ε : TwoLines.Quadratic G) where
  i : F.H.I
  moved : ∀ l, ∃ X g, (v l).Level (m l) X g ∧
    ClassSet.translate F.H.K Γ F.U (e ((v l).i g)) (F.H.B i) ≠ F.H.B i
  irreducible : Absolute (F.H.residual i)
  det : ∀ g, (F.H.residual i g).val.det = 1
  unram : R ≤ (F.H.residual i).ker
  p : ∀ l, TwoLines.LocalPair (F.H.residual i) (loc l)
  size : ∀ l, (p l).w ∈ wild l ∧ (p l).size = (Fintype.card (v l).F)^(2*m l+1)
  B : GL (Fin 2) k
  sign : TwoLines.Sign (basisChange (F.H.residual i) B) ε
  diag : (basisChange (F.H.residual i) B (loc t (p t).w)).val =
    diagonal ![((p t).α (p t).w).val, ((p t).β (p t).w).val]

variable {ε : TwoLines.Quadratic G} {C : Counting Q}

theorem lines_at_depth [CharP k 2] [IsAlgClosed k] [CompactSpace G]
    (prime : ∀ l, (Fintype.card (v l).F).Prime)
    (pos : C.Positive good) (ch : C.Chebotarev frob) (sep : Separates ε R loc)
    (t : J) (z₀ : (J → ℕ) → T → k)
    (prod : ∀ m, Prescribed j Δ supp v m W Z (z₀ m))
    (spec : ∀ q ∈ good, ∀ m, EvenSpectrum (D q).i (D q).ψ (D q).d.O (z₀ m)) :
    ∃ d : ℕ, ∀ m : J → ℕ, d ≤ m t →
      ∀ F : ClassicalLevel e ν Γ Δ v t m (z₀ m) frob D good R loc wild,
        Nonempty (LinesAt F ε) := by
  obtain ⟨d,large⟩ := global_lines k pos ch
  refine ⟨d,fun m big F => ?_⟩
  obtain ⟨i,fi,traces,moved,unram,det,p,size⟩ :=
    F.choose prime (prod m) (fun q h => spec q h m)
  have enough : d ≤ (p t).size := by
    rw [(size t).2]
    exact le_trans (show d ≤ 2*m t+1 by omega) (Nat.lt_pow_self (prime t).one_lt).le
  obtain ⟨irr,B,sign,diag⟩ := large (F.H.residual i) (F.H.residual_lc i) fi
    (Eventually.of_forall traces) sep unram p t enough
  exact ⟨⟨i,moved,irr,det,unram,p,size,B,sign,diag⟩⟩

end
end ACSP.Balls
