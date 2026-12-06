/-
Copyright 2026 Patrick McMorrow.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import LeanComplexity.Complexity
public import Mathlib.Tactic

/-!
# P-Optimal Proof Systems under `P = NP`

**[PROVED — classical textbook result (Cook–Reckhow 1979; Pudlák 2017)]**

If `P = NP`, then every nonempty `NP`-complete (in fact every nonempty language in `NP`, and hence
in `P`) admits a `p`-optimal propositional proof system in the sense of Cook and Reckhow (1979):
namely the polynomial-time function sending `π ↦ if L π then π else y₀` for a fixed `y₀ ∈ L`.

This module hosts the standalone, self-contained `FinTM2` construction and proof linked from
`google-deepmind/formal-conjectures` (`FormalConjectures/Paper/PudlakFiniteDomainConjectures.lean`,
`sat_no_p_optimal_proof_system.variants.exists_of_P_eq_NP`).
-/

@[expose] public section

namespace ComplexityTheory.PudlakProofSystemOptimal

open ComplexityTheory

/-- `A` many-one reduces to `B` in polynomial time. -/
def ManyOneReducible (A B : DecisionProblem) : Prop :=
  ∃ f : List Bool → List Bool, IsPolyTime f ∧ ∀ x, A x = B (f x)

/-- `L` is complete for the class `C` under polynomial-time many-one reductions. -/
def IsCompleteFor (C : DecisionComplexityClass) (L : DecisionProblem) : Prop :=
  L ∈ C ∧ ∀ L' ∈ C, ManyOneReducible L' L

/-- A Cook–Reckhow proof system for `L`: a polynomial-time function whose range is `L`. -/
def IsProofSystem (L : DecisionProblem) (P : List Bool → List Bool) : Prop :=
  IsPolyTime P ∧ ∀ y, L y ↔ ∃ π, P π = y

/-- `P` p-simulates `Q` via a polynomial-time proof translator. -/
def PSimulates (P Q : List Bool → List Bool) : Prop :=
  ∃ h : List Bool → List Bool, IsPolyTime h ∧ ∀ π, P (h π) = Q π

/-- `P` is a p-optimal proof system for `L`. -/
def IsPOptimalProofSystem (L : DecisionProblem) (P : List Bool → List Bool) : Prop :=
  IsProofSystem L P ∧ ∀ Q, IsProofSystem L Q → PSimulates P Q

section OptimalProofSystemHelpers

open BitstringEncoding Computability StateTransition Turing

private noncomputable def evalsToInTime_step {σ : Type*} {f : σ → Option σ} {a b : σ} {c : Option σ} {m : ℕ}
    (hstep : f a = some b) (hrest : EvalsToInTime f b c m) :
    EvalsToInTime f a c (m + 1) where
  steps := hrest.steps + 1
  evals_in_steps := by
    rw [Function.iterate_succ_apply]
    change (flip bind f)^[hrest.steps] (f a) = c
    rw [hstep]
    exact hrest.evals_in_steps
  steps_le_m := Nat.add_le_add_right hrest.steps_le_m 1

private noncomputable def evalsToInTime_mono {σ : Type*} {f : σ → Option σ} {a : σ} {c : Option σ} {m₁ m₂ : ℕ}
    (h : EvalsToInTime f a c m₁) (hle : m₁ ≤ m₂) : EvalsToInTime f a c m₂ where
  steps := h.steps
  evals_in_steps := h.evals_in_steps
  steps_le_m := le_trans h.steps_le_m hle

private lemma iterate_bind_none {σ : Type*} (f : σ → Option σ) :
    ∀ n : ℕ, (flip bind f)^[n] none = none
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact iterate_bind_none f n

private inductive OptStack (K : Type)
  | io : OptStack K
  | save : OptStack K
  | rev : OptStack K
  | sub : K → OptStack K
  deriving DecidableEq

private inductive OptLabel (Λ : Type)
  | dup : OptLabel Λ
  | loadSub : OptLabel Λ
  | sub : Λ → OptLabel Λ
  | check : OptLabel Λ
  | copySave : OptLabel Λ
  | clearSave : OptLabel Λ

private def OptΓ (M : FinTM2) : OptStack M.K → Type
  | .io => Bool
  | .save => Bool
  | .rev => Bool
  | .sub k => M.Γ k

private def mkOptStk {M : FinTM2} (io save rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    ∀ k : OptStack M.K, List (OptΓ M k)
  | .io => io
  | .save => save
  | .rev => rev
  | .sub k => S k

private lemma update_mkOptStk_io {M : FinTM2} (io io' save rev : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    Function.update (mkOptStk io save rev S) .io io' = mkOptStk io' save rev S := by
  funext x
  cases x <;> (simp [mkOptStk, Function.update]; rfl)

private lemma update_mkOptStk_save {M : FinTM2} (io save save' rev : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    Function.update (mkOptStk io save rev S) .save save' = mkOptStk io save' rev S := by
  funext x
  cases x <;> (simp [mkOptStk, Function.update]; rfl)

private lemma update_mkOptStk_rev {M : FinTM2} (io save rev rev' : List Bool)
    (S : ∀ k, List (M.Γ k)) :
    Function.update (mkOptStk io save rev S) .rev rev' = mkOptStk io save rev' S := by
  funext x
  cases x <;> (simp [mkOptStk, Function.update]; rfl)

private lemma update_mkOptStk_sub {M : FinTM2} (io save rev : List Bool)
    (S : ∀ k, List (M.Γ k)) (k : M.K) (l : List (M.Γ k)) :
    Function.update (mkOptStk io save rev S) (.sub k) l =
      mkOptStk io save rev (Function.update S k l) := by
  funext x
  cases x with
  | io => simp [mkOptStk, Function.update]; rfl
  | save => simp [mkOptStk, Function.update]; rfl
  | rev => simp [mkOptStk, Function.update]; rfl
  | sub k' =>
      by_cases h : k' = k
      · subst h; simp [mkOptStk, Function.update]; rfl
      · simp [mkOptStk, Function.update, h]; rfl

private def pushListIO {M : FinTM2} (l : List Bool)
    (q : TM2.Stmt (OptΓ M) (OptLabel M.Λ) (Option Bool × M.σ)) :
    TM2.Stmt (OptΓ M) (OptLabel M.Λ) (Option Bool × M.σ) :=
  l.foldl (fun acc b => .push .io (fun _ => b) acc) q

private lemma stepAux_pushListIO {M : FinTM2} (l : List Bool)
    (q : TM2.Stmt (OptΓ M) (OptLabel M.Λ) (Option Bool × M.σ))
    (v : Option Bool × M.σ) (io save rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    TM2.stepAux (pushListIO l q) v (mkOptStk io save rev S) =
      TM2.stepAux q v (mkOptStk (l ++ io) save rev S) := by
  induction l generalizing q with
  | nil => rfl
  | cons b t ih =>
      change TM2.stepAux (pushListIO t (.push .io (fun _ => b) q)) v (mkOptStk io save rev S) = _
      rw [ih (.push .io (fun _ => b) q)]
      simp only [TM2.stepAux, mkOptStk]
      erw [update_mkOptStk_io]
      rfl

private def embedOpt {M : FinTM2} :
    TM2.Stmt M.Γ M.Λ M.σ → TM2.Stmt (OptΓ M) (OptLabel M.Λ) (Option Bool × M.σ)
  | .push k f q => .push (.sub k) (fun s => f s.2) (embedOpt q)
  | .peek k f q => .peek (.sub k) (fun s o => (s.1, f s.2 o)) (embedOpt q)
  | .pop k f q => .pop (.sub k) (fun s o => (s.1, f s.2 o)) (embedOpt q)
  | .load f q => .load (fun s => (s.1, f s.2)) (embedOpt q)
  | .branch f q₁ q₂ => .branch (fun s => f s.2) (embedOpt q₁) (embedOpt q₂)
  | .goto f => .goto (fun s => .sub (f s.2))
  | .halt => .goto (fun _ => .check)

private lemma stepAux_embedOpt {M : FinTM2}
    (q : TM2.Stmt M.Γ M.Λ M.σ) (vo : Option Bool) (v : M.σ)
    (io save rev : List Bool) (S : ∀ k, List (M.Γ k)) :
    let r := TM2.stepAux q v S
    TM2.stepAux (embedOpt q) (vo, v) (mkOptStk io save rev S) =
      ⟨some (r.l.elim .check .sub), (vo, r.var), mkOptStk io save rev r.stk⟩ := by
  induction q generalizing v S with
  | push k f q ih =>
      simp only [embedOpt, TM2.stepAux, mkOptStk]
      erw [update_mkOptStk_sub]
      exact ih v (Function.update S k (f v :: S k))
  | peek k f q ih =>
      simp only [embedOpt, TM2.stepAux, mkOptStk]
      exact ih (f v (S k).head?) S
  | pop k f q ih =>
      simp only [embedOpt, TM2.stepAux, mkOptStk]
      erw [update_mkOptStk_sub]
      exact ih (f v (S k).head?) (Function.update S k (S k).tail)
  | load f q ih =>
      simp only [embedOpt, TM2.stepAux]
      exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
      simp only [embedOpt, TM2.stepAux]
      cases f v
      · exact ih₂ v S
      · exact ih₁ v S
  | goto f => simp [embedOpt, TM2.stepAux]
  | halt => simp [embedOpt, TM2.stepAux]

private lemma iterate_step_embedOpt {M : FinTM2}
    (m_host : OptLabel M.Λ → TM2.Stmt (OptΓ M) (OptLabel M.Λ) (Option Bool × M.σ))
    (hm : ∀ l : M.Λ, m_host (.sub l) = embedOpt (M.m l)) (save : List Bool) :
    ∀ (steps : ℕ) (l : M.Λ) (v v' : M.σ) (S S' : ∀ k, List (M.Γ k)),
      (flip bind M.step)^[steps] (some ⟨some l, v, S⟩) = some ⟨none, v', S'⟩ →
      (flip bind (TM2.step m_host))^[steps]
          (some ⟨some (.sub l), (none, v), mkOptStk [] save [] S⟩) =
        some ⟨some .check, (none, v'), mkOptStk [] save [] S'⟩ := by
  intro steps
  induction steps with
  | zero =>
      intro l v v' S S' h
      simp only [Function.iterate_zero_apply] at h
      cases h
  | succ steps ih =>
      intro l v v' S S' h
      rw [Function.iterate_succ_apply] at h ⊢
      change (flip bind M.step)^[steps] (M.step ⟨some l, v, S⟩) = _ at h
      change (flip bind (TM2.step m_host))^[steps]
        (TM2.step m_host ⟨some (.sub l), (none, v), mkOptStk [] save [] S⟩) = _
      have hMstep : M.step ⟨some l, v, S⟩ = some (TM2.stepAux (M.m l) v S) := rfl
      have hHstep : TM2.step m_host ⟨some (.sub l), (none, v), mkOptStk [] save [] S⟩ =
          some (TM2.stepAux (embedOpt (M.m l)) (none, v) (mkOptStk [] save [] S)) := by
        simp [TM2.step, hm]
      rw [hMstep] at h
      rw [hHstep, stepAux_embedOpt]
      rcases hr : TM2.stepAux (M.m l) v S with ⟨rl, rv, rs⟩
      rw [hr] at h
      cases rl with
      | none =>
          cases steps with
          | zero =>
              simp only [Function.iterate_zero_apply, Option.some.injEq] at h ⊢
              rcases h with ⟨⟩
              rfl
          | succ steps' =>
              change (flip bind M.step)^[steps'] (M.step ⟨none, rv, rs⟩) = _ at h
              have hnone : M.step ⟨none, rv, rs⟩ = none := rfl
              rw [hnone, iterate_bind_none] at h
              nomatch h
      | some l' =>
          exact ih l' rv v' rs S' h

private lemma isPolyTime_select_self_or_const {L : DecisionProblem} (hL : IsPolyTime L)
    (y₀ : List Bool) :
    IsPolyTime (fun π : List Bool => if L π then π else y₀) := by
  obtain ⟨h⟩ := hL
  let M := h.tm
  let : Fintype M.K := M.kFin
  let : Fintype M.Λ := M.ΛFin
  let : Fintype M.σ := M.σFin
  let : Fintype (OptStack M.K) :=
    Fintype.ofEquiv (Fin 3 ⊕ M.K)
      { toFun := fun
          | .inl 0 => .io
          | .inl 1 => .save
          | .inl 2 => .rev
          | .inr k => .sub k
        invFun := fun
          | .io => .inl 0
          | .save => .inl 1
          | .rev => .inl 2
          | .sub k => .inr k
        left_inv := fun x => by
          rcases x with i | k
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let : Fintype (OptLabel M.Λ) :=
    Fintype.ofEquiv (Fin 5 ⊕ M.Λ)
      { toFun := fun
          | .inl 0 => .dup
          | .inl 1 => .loadSub
          | .inl 2 => .check
          | .inl 3 => .copySave
          | .inl 4 => .clearSave
          | .inr l => .sub l
        invFun := fun
          | .dup => .inl 0
          | .loadSub => .inl 1
          | .check => .inl 2
          | .copySave => .inl 3
          | .clearSave => .inl 4
          | .sub l => .inr l
        left_inv := fun x => by
          rcases x with i | l
          · fin_cases i <;> rfl
          · rfl
        right_inv := fun x => by cases x <;> rfl }
  let tm : FinTM2 :=
    { K := OptStack M.K
      k₀ := .io
      k₁ := .io
      Γ := OptΓ M
      Λ := OptLabel M.Λ
      main := .dup
      σ := Option Bool × M.σ
      initialState := (none, M.initialState)
      Γk₀Fin := (inferInstance : Fintype Bool)
      m := fun
        | .dup =>
            .pop .io (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .save (fun s => s.1.getD false)
                  (.push .rev (fun s => s.1.getD false)
                    (.load (fun s => (none, s.2)) (.goto fun _ => .dup))))
                (.load (fun s => (none, s.2)) (.goto fun _ => .loadSub)))
        | .loadSub =>
            .pop .rev (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push (.sub M.k₀) (fun s => h.inputAlphabet.invFun (s.1.getD false))
                  (.load (fun s => (none, s.2)) (.goto fun _ => .loadSub)))
                (.load (fun s => (none, s.2)) (.goto fun _ => .sub M.main)))
        | .sub l => embedOpt (M.m l)
        | .check =>
            .pop (.sub M.k₁) (fun s o => (o.map h.outputAlphabet, s.2))
              (.branch (fun s => s.1 == some true)
                (.load (fun s => (none, s.2)) (.goto fun _ => .copySave))
                (.load (fun s => (none, s.2)) (.goto fun _ => .clearSave)))
        | .copySave =>
            .pop .save (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.push .io (fun s => s.1.getD false)
                  (.load (fun s => (none, s.2)) (.goto fun _ => .copySave)))
                (.load (fun s => (none, s.2)) .halt))
        | .clearSave =>
            .pop .save (fun s o => (o, s.2))
              (.branch (fun s => s.1.isSome)
                (.load (fun s => (none, s.2)) (.goto fun _ => .clearSave))
                (.load (fun s => (none, s.2)) (pushListIO (bitEncode y₀) .halt))) }
  have hdup : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .dup, (none, M.initialState), mkOptStk xs acc acc (fun _ => [])⟩
        (some ⟨some .loadSub, (none, M.initialState),
          mkOptStk [] (xs.reverse ++ acc) (xs.reverse ++ acc) (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .dup, (none, M.initialState), mkOptStk [] acc acc (fun _ => [])⟩ =
            some ⟨some .loadSub, (none, M.initialState), mkOptStk [] acc acc (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .dup) _ _) = _
          dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkOptStk_io]
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .dup, (none, M.initialState), mkOptStk (b :: xs) acc acc (fun _ => [])⟩ =
            some ⟨some .dup, (none, M.initialState),
              mkOptStk xs (b :: acc) (b :: acc) (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .dup) _ _) = _
          dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
            Option.getD_some]
          congr 1; congr 1
          erw [update_mkOptStk_io, update_mkOptStk_save, update_mkOptStk_rev]
          rfl
        have hrest := ih (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hload : ∀ (xs save acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .loadSub, (none, M.initialState),
          mkOptStk [] save xs (initList M (acc.map h.inputAlphabet.invFun)).stk⟩
        (some ⟨some (.sub M.main), (none, M.initialState),
          mkOptStk [] save [] (initList M ((xs.reverse ++ acc).map h.inputAlphabet.invFun)).stk⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro save acc
        have hstep : tm.step
            ⟨some .loadSub, (none, M.initialState),
              mkOptStk [] save [] (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ =
            some ⟨some (.sub M.main), (none, M.initialState),
              mkOptStk [] save [] (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadSub) _ _) = _
          dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkOptStk_rev]
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro save acc
        have hstep : tm.step
            ⟨some .loadSub, (none, M.initialState),
              mkOptStk [] save (b :: xs) (initList M (acc.map h.inputAlphabet.invFun)).stk⟩ =
            some ⟨some .loadSub, (none, M.initialState),
              mkOptStk [] save xs (initList M ((b :: acc).map h.inputAlphabet.invFun)).stk⟩ := by
          change some (TM2.stepAux (tm.m .loadSub) _ _) = _
          dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
            Option.getD_some]
          congr 1; congr 1
          erw [update_mkOptStk_rev, update_mkOptStk_sub]
          dsimp only [mkOptStk]
          congr 1; funext k
          by_cases hk : k = M.k₀
          · subst hk; simp [initList]
          · simp [initList, hk]
        have hrest := ih save (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hcopy : ∀ (xs acc : List Bool),
      EvalsToInTime tm.step
        ⟨some .copySave, (none, M.initialState), mkOptStk acc xs [] (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkOptStk (xs.reverse ++ acc) [] [] (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        intro acc
        have hstep : tm.step
            ⟨some .copySave, (none, M.initialState), mkOptStk acc [] [] (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkOptStk acc [] [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .copySave) _ _) = _
          dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          congr 1; congr 1
          erw [update_mkOptStk_save]
        simp only [List.length_nil, List.reverse_nil, List.nil_append, Nat.zero_add]
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        intro acc
        have hstep : tm.step
            ⟨some .copySave, (none, M.initialState), mkOptStk acc (b :: xs) [] (fun _ => [])⟩ =
            some ⟨some .copySave, (none, M.initialState),
              mkOptStk (b :: acc) xs [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .copySave) _ _) = _
          dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true,
            Option.getD_some]
          congr 1; congr 1
          erw [update_mkOptStk_save, update_mkOptStk_io]
          rfl
        have hrest := ih (b :: acc)
        have hrev : xs.reverse ++ b :: acc = (b :: xs).reverse ++ acc := by simp
        rw [hrev] at hrest
        exact evalsToInTime_step hstep hrest
  have hclear : ∀ (xs : List Bool),
      EvalsToInTime tm.step
        ⟨some .clearSave, (none, M.initialState), mkOptStk [] xs [] (fun _ => [])⟩
        (some ⟨none, (none, M.initialState), mkOptStk (bitEncode y₀) [] [] (fun _ => [])⟩)
        (xs.length + 1) := by
    intro xs
    induction xs with
    | nil =>
        have hstep : tm.step
            ⟨some .clearSave, (none, M.initialState), mkOptStk [] [] [] (fun _ => [])⟩ =
            some ⟨none, (none, M.initialState), mkOptStk (bitEncode y₀) [] [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .clearSave) _ _) = _
          dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
          simp only [List.head?_nil, List.tail_nil, Option.isSome_none, cond_false]
          erw [update_mkOptStk_save]
          rw [stepAux_pushListIO]
          simp only [TM2.stepAux, List.append_nil]
          rfl
        exact evalsToInTime_step hstep (EvalsToInTime.refl _ _)
    | cons b xs ih =>
        have hstep : tm.step
            ⟨some .clearSave, (none, M.initialState), mkOptStk [] (b :: xs) [] (fun _ => [])⟩ =
            some ⟨some .clearSave, (none, M.initialState), mkOptStk [] xs [] (fun _ => [])⟩ := by
          change some (TM2.stepAux (tm.m .clearSave) _ _) = _
          dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
          simp only [List.head?_cons, List.tail_cons, Option.isSome_some, cond_true]
          congr 1; congr 1
          erw [update_mkOptStk_save]
        exact evalsToInTime_step hstep ih
  refine ⟨{
    tm := tm
    inputAlphabet := Equiv.refl Bool
    outputAlphabet := Equiv.refl Bool
    time := Polynomial.C 3 * Polynomial.X + Polynomial.C 4 + h.time
    outputsFun := fun π => by
      let u : List Bool := bitEncode π
      have hinit : initList tm (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List Bool)).encode π)) =
          ⟨some .dup, (none, M.initialState), mkOptStk u [] [] (fun _ => [])⟩ := by
        unfold initList
        congr 1
        funext k
        cases k with
        | io => simp [tm, mkOptStk]; exact List.map_id _
        | save => rfl
        | rev => rfl
        | sub _ => rfl
      have hhalt : ∀ w : List Bool,
          haltList tm (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List Bool)).encode w)) =
          ⟨none, (none, M.initialState), mkOptStk (bitEncode w) [] [] (fun _ => [])⟩ := by
        intro w
        unfold haltList
        congr 1
        funext k
        cases k with
        | io => simp [tm, mkOptStk]; exact List.map_id _
        | save => rfl
        | rev => rfl
        | sub _ => rfl
      have hp1 : EvalsToInTime tm.step
          (initList tm (List.map (Equiv.refl Bool).invFun
            ((BitstringEncoding.toEncoding (α := List Bool)).encode π)))
          (some ⟨some .loadSub, (none, M.initialState),
            mkOptStk [] u.reverse u.reverse (fun _ => [])⟩)
          (u.length + 1) := by
        rw [hinit]
        have h' := hdup u []
        simp only [List.append_nil] at h'
        exact h'
      have hp2 : EvalsToInTime tm.step
          ⟨some .loadSub, (none, M.initialState),
            mkOptStk [] u.reverse u.reverse (fun _ => [])⟩
          (some ⟨some (.sub M.main), (none, M.initialState),
            mkOptStk [] u.reverse [] (initList M (u.map h.inputAlphabet.invFun)).stk⟩)
          (u.length + 1) := by
        have hnil : (initList M ([].map h.inputAlphabet.invFun)).stk = fun _ => [] := by
          funext k; unfold initList; dsimp only; split_ifs with hk
          · cases hk; rfl
          · rfl
        have h2 := hload u.reverse u.reverse []
        rw [hnil, List.reverse_reverse, List.append_nil, List.length_reverse] at h2
        exact h2
      have hp3_raw := h.outputsFun π
      have hp3 : EvalsToInTime tm.step
          ⟨some (.sub M.main), (none, M.initialState),
            mkOptStk [] u.reverse [] (initList M (u.map h.inputAlphabet.invFun)).stk⟩
          (some ⟨some .check, (none, M.initialState),
            mkOptStk [] u.reverse []
              (haltList M (([L π] : List Bool).map h.outputAlphabet.invFun)).stk⟩)
          (h.time.eval u.length) :=
        ⟨⟨hp3_raw.steps, iterate_step_embedOpt tm.m (fun _ => rfl) u.reverse hp3_raw.steps
          M.main M.initialState M.initialState _ _ hp3_raw.evals_in_steps⟩, hp3_raw.steps_le_m⟩
      have htail_empty :
          Function.update (haltList M (([L π] : List Bool).map h.outputAlphabet.invFun)).stk M.k₁ [] =
            fun _ => [] := by
        funext k
        by_cases hk : k = M.k₁
        · subst hk; simp
        · simp [haltList, hk]
      have hhead :
          (haltList M (([L π] : List Bool).map h.outputAlphabet.invFun)).stk M.k₁ =
            [h.outputAlphabet.invFun (L π)] := by
        simp [haltList]
      have hinv : h.outputAlphabet (h.outputAlphabet.invFun (L π)) = L π :=
        h.outputAlphabet.right_inv (L π)
      cases hLπ : L π with
      | true =>
          rw [hLπ] at hinv
          have hcheck : tm.step
              ⟨some .check, (none, M.initialState),
                mkOptStk [] u.reverse []
                  (haltList M (([L π] : List Bool).map h.outputAlphabet.invFun)).stk⟩ =
              some ⟨some .copySave, (none, M.initialState),
                mkOptStk [] u.reverse [] (fun _ => [])⟩ := by
            change some (TM2.stepAux (tm.m .check) _ _) = _
            dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
            rw [hhead, hLπ]
            simp only [List.head?_cons, List.tail_cons, Option.map_some, hinv, beq_self_eq_true,
              cond_true]
            congr 1; congr 1
            erw [update_mkOptStk_sub]
            rw [hLπ] at htail_empty
            exact congrArg (mkOptStk [] u.reverse []) htail_empty
          have hp4 : EvalsToInTime tm.step
              ⟨some .check, (none, M.initialState),
                mkOptStk [] u.reverse []
                  (haltList M (([L π] : List Bool).map h.outputAlphabet.invFun)).stk⟩
              (some ⟨none, (none, M.initialState), mkOptStk u [] [] (fun _ => [])⟩)
              (u.length + 1 + 1) := by
            have hc := hcopy u.reverse []
            rw [List.reverse_reverse, List.append_nil, List.length_reverse] at hc
            exact evalsToInTime_step hcheck hc
          have hchain := ((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans _ _ _ _ _ _ hp4
          unfold TM2OutputsInTime
          simp only [ite_true, Option.map_some]
          rw [hhalt π]
          refine evalsToInTime_mono hchain ?_
          change (u.length + 1 + 1) + (h.time.eval u.length + ((u.length + 1) + (u.length + 1))) ≤
            (Polynomial.C 3 * Polynomial.X + Polynomial.C 4 + h.time).eval u.length
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
      | false =>
          rw [hLπ] at hinv
          have hcheck : tm.step
              ⟨some .check, (none, M.initialState),
                mkOptStk [] u.reverse []
                  (haltList M (([L π] : List Bool).map h.outputAlphabet.invFun)).stk⟩ =
              some ⟨some .clearSave, (none, M.initialState),
                mkOptStk [] u.reverse [] (fun _ => [])⟩ := by
            change some (TM2.stepAux (tm.m .check) _ _) = _
            dsimp only [tm, TM2.stepAux, mkOptStk, OptΓ]
            rw [hhead, hLπ]
            simp only [List.head?_cons, List.tail_cons, Option.map_some, hinv]
            change some (TM2.Cfg.mk (some OptLabel.clearSave) (none, M.initialState) _) = _
            congr 1; congr 1
            erw [update_mkOptStk_sub]
            rw [hLπ] at htail_empty
            exact congrArg (mkOptStk [] u.reverse []) htail_empty
          have hp4 : EvalsToInTime tm.step
              ⟨some .check, (none, M.initialState),
                mkOptStk [] u.reverse []
                  (haltList M (([L π] : List Bool).map h.outputAlphabet.invFun)).stk⟩
              (some ⟨none, (none, M.initialState), mkOptStk (bitEncode y₀) [] [] (fun _ => [])⟩)
              (u.length + 1 + 1) := by
            have hc := hclear u.reverse
            rw [List.length_reverse] at hc
            exact evalsToInTime_step hcheck hc
          have hchain := ((hp1.trans _ _ _ _ _ _ hp2).trans _ _ _ _ _ _ hp3).trans _ _ _ _ _ _ hp4
          unfold TM2OutputsInTime
          simp only [Bool.false_eq_true, ite_false, Option.map_some]
          rw [hhalt y₀]
          refine evalsToInTime_mono hchain ?_
          change (u.length + 1 + 1) + (h.time.eval u.length + ((u.length + 1) + (u.length + 1))) ≤
            (Polynomial.C 3 * Polynomial.X + Polynomial.C 4 + h.time).eval u.length
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega }⟩

end OptimalProofSystemHelpers

/--
**If `P = NP` then every NP-complete language has a p-optimal proof system.**

The map sending `π` to itself when `π ∈ L` and to a fixed element of `L` otherwise is then
polynomial-time, and every proof system `Q` for `L` is p-simulated by it via `Q` itself.
-/
theorem exists_p_optimal_proof_system_of_P_eq_NP (h : P = NP)
    (L : DecisionProblem) (hL : IsCompleteFor NP L) (hne : ∃ y, L y = true) :
    ∃ P : List Bool → List Bool, IsPOptimalProofSystem L P := by
  have hLP : IsPolyTime L := by
    have hmem : L ∈ NP := hL.1
    rw [← h] at hmem
    exact hmem
  obtain ⟨y₀, hy₀⟩ := hne
  let Popt : List Bool → List Bool := fun π => if L π then π else y₀
  refine ⟨Popt, ⟨isPolyTime_select_self_or_const hLP y₀, fun y => ?_⟩, fun Q hQ => ?_⟩
  · constructor
    · intro hy
      exact ⟨y, by simp [Popt, hy]⟩
    · rintro ⟨π, rfl⟩
      dsimp only [Popt]
      split_ifs with hπ
      · exact hπ
      · exact hy₀
  · refine ⟨Q, hQ.1, fun π => ?_⟩
    have hQπ : L (Q π) = true := (hQ.2 (Q π)).2 ⟨π, rfl⟩
    simp [Popt, hQπ]

end ComplexityTheory.PudlakProofSystemOptimal
