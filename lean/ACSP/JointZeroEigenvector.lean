import ACSP.DivisionDimensionModTwo

/-! # Passing from Hecke squares to the common kernel

Choose a vector on the given eigenline or eigenspace for which the
intersection of the kernels of operators killing it is smallest.
Applying another nonzero operator would shrink this intersection. -/
namespace ACSP.OddDivision
open Module ClassSet Picard Weil
noncomputable section
variable {k V Q : Type} [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (T : Q → End k V)


def killedAt (x : V) : Submodule k V := ⨅ q : Q, ⨅ _ : T q x = 0, (T q).ker

omit [FiniteDimensional k V] in
theorem mem_killedAt (x y : V) :
    y ∈ killedAt T x ↔ ∀ q, T q x = 0 → T q y = 0 := by
  simp only [killedAt,Submodule.mem_iInf,LinearMap.mem_ker]

theorem joint_zero (comm : ∀ q r, Commute (T q) (T r))
    (L : Submodule k V) (st : ∀ q x, x ∈ L → T q x ∈ L)
    {x : V} (hx : x ∈ L) (nz : x ≠ 0) (sq : ∀ q, T q (T q x) = 0) :
    ∃ y ∈ L, y ≠ 0 ∧ ∀ q, T q y = 0 := by
  classical
  have start : ∃ m : ℕ, ∃ z ∈ L, z ≠ 0 ∧ (∀ q, T q (T q z) = 0) ∧
      finrank k (killedAt T z) = m :=
    ⟨_,x,hx,nz,sq,rfl⟩
  obtain ⟨z,hz,ne,h2,eq⟩ := Nat.find_spec start
  refine ⟨z,hz,ne,fun q => ?_⟩
  by_contra move
  have swap (r : Q) (v : V) : T r (T q v) = T q (T r v) :=
    DFunLike.congr_fun (comm r q).eq v
  have sq' (r : Q) : T r (T r (T q z)) = 0 := by
    rw [swap,swap,h2,map_zero]
  have lt : killedAt T (T q z) < killedAt T z := by
    refine lt_of_le_not_ge ?_ ?_
    · intro w hw
      apply (mem_killedAt T z w).mpr
      intro r hr
      exact (mem_killedAt T _ _).mp hw r (by rw [swap,hr,map_zero])
    intro le
    have mem : z ∈ killedAt T z := (mem_killedAt T z z).mpr (fun _ h => h)
    exact move ((mem_killedAt T _ _).mp (le mem) q (h2 q))
  have bound := Nat.find_min' start (m := finrank k (killedAt T (T q z)))
    ⟨_,st q z hz,move,sq',rfl⟩
  exact (Submodule.finrank_lt_finrank_of_lt lt).not_ge (eq.trans_le bound)

end
end ACSP.OddDivision
