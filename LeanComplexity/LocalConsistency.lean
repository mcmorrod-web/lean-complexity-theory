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

public import LeanComplexity.ProofComplexity

/-!
# Local Consistency, Bounded-Width Resolution, and the Atserias–Dalmau Barrier
-/

@[expose] public section

namespace ComplexityTheory.LocalConsistency

open ComplexityTheory.ProofComplexity

variable {n : ℕ}

/-! ## Section 1: Partial assignments and k-consistent families -/

/-- A partial assignment, represented as the finite set of literals it makes true. -/
abbrev PartialAssignment (n : ℕ) := Finset (ResLiteral n)

/-- A literal set is a (consistent) partial assignment if it never contains a literal together
with its negation. -/
def IsConsistent (ρ : PartialAssignment n) : Prop := ∀ ℓ ∈ ρ, ℓ.neg ∉ ρ

/-- `ρ` falsifies the clause `C` if it sets every literal of `C` to false. -/
def Falsifies (ρ : PartialAssignment n) (C : Clause n) : Prop := ∀ ℓ ∈ C, ℓ.neg ∈ ρ

/-- `ρ` is defined on the variable `x`. -/
def Defines (ρ : PartialAssignment n) (x : Fin n) : Prop := (x, true) ∈ ρ ∨ (x, false) ∈ ρ

instance (ρ : PartialAssignment n) : Decidable (IsConsistent ρ) := by
  unfold IsConsistent; infer_instance

instance (ρ : PartialAssignment n) (C : Clause n) : Decidable (Falsifies ρ C) := by
  unfold Falsifies; infer_instance

instance (ρ : PartialAssignment n) (x : Fin n) : Decidable (Defines ρ x) := by
  unfold Defines; infer_instance

/-- A **k-consistent family** for `F` (Kolaitis–Vardi 2000; Atserias–Dalmau 2008): a nonempty,
downward-closed family of partial assignments of size `≤ k`, none of which falsifies a clause
of `F`, with the forth (extension) property for assignments of size `< k`. Equivalently, a
winning strategy for the Duplicator in the existential `k`-pebble game on `F`. -/
structure IsKConsistentFamily (F : CNF n) (k : ℕ) (H : Set (PartialAssignment n)) : Prop where
  nonempty : H.Nonempty
  consistent : ∀ ρ ∈ H, IsConsistent ρ
  card_le : ∀ ρ ∈ H, ρ.card ≤ k
  down_closed : ∀ ρ ∈ H, ∀ σ, σ ⊆ ρ → σ ∈ H
  forth : ∀ ρ ∈ H, ρ.card < k → ∀ x : Fin n, ∃ ρ' ∈ H, ρ ⊆ ρ' ∧ Defines ρ' x
  not_falsifies : ∀ ρ ∈ H, ∀ C ∈ F, ¬ Falsifies ρ C

/-- `F` admits a k-consistent family. -/
def HasKConsistentFamily (F : CNF n) (k : ℕ) : Prop :=
  ∃ H : Set (PartialAssignment n), IsKConsistentFamily F k H

/-- The **k-consistency refuter** rejects `F` exactly when `F` has no k-consistent family
(i.e. when establishing strong k-consistency derives a contradiction). -/
def KConsistencyRefutes (F : CNF n) (k : ℕ) : Prop := ¬ HasKConsistentFamily F k

theorem falsifies_empty (ρ : PartialAssignment n) : Falsifies ρ ∅ := by
  intro ℓ hℓ
  exact absurd hℓ (Finset.notMem_empty ℓ)

theorem Falsifies.mono {ρ σ : PartialAssignment n} {C : Clause n} (h : Falsifies σ C)
    (hsub : σ ⊆ ρ) : Falsifies ρ C :=
  fun ℓ hℓ => hsub (h ℓ hℓ)

theorem Falsifies.of_subset {ρ : PartialAssignment n} {C D : Clause n} (h : Falsifies ρ C)
    (hsub : D ⊆ C) : Falsifies ρ D :=
  fun ℓ hℓ => h ℓ (hsub hℓ)

theorem resLiteral_neg_injective : Function.Injective (ResLiteral.neg (n := n)) :=
  fun _ _ h => ResLiteral.neg_inj h

theorem Falsifies.image_neg_subset {ρ : PartialAssignment n} {C : Clause n}
    (h : Falsifies ρ C) : C.image ResLiteral.neg ⊆ ρ := by
  intro ℓ hℓ
  rcases Finset.mem_image.mp hℓ with ⟨ℓ', hℓ', rfl⟩
  exact h ℓ' hℓ'

/-- A clause falsified by `ρ` has width at most `|ρ|`. -/
theorem Falsifies.width_le {ρ : PartialAssignment n} {C : Clause n} (h : Falsifies ρ C) :
    C.width ≤ ρ.card := by
  have h1 := Finset.card_le_card h.image_neg_subset
  rwa [Finset.card_image_of_injective _ resLiteral_neg_injective] at h1

theorem falsifies_image_neg (C : Clause n) : Falsifies (C.image ResLiteral.neg) C :=
  fun _ hℓ => Finset.mem_image_of_mem _ hℓ

theorem eq_empty_of_falsifies_empty {C : Clause n} (h : Falsifies ∅ C) : C = ∅ := by
  ext ℓ
  simp only [Finset.notMem_empty, iff_false]
  intro hℓ
  exact Finset.notMem_empty _ (h ℓ hℓ)

theorem IsKConsistentFamily.empty_mem {F : CNF n} {k : ℕ} {H : Set (PartialAssignment n)}
    (hH : IsKConsistentFamily F k H) : (∅ : PartialAssignment n) ∈ H := by
  obtain ⟨ρ, hρ⟩ := hH.nonempty
  exact hH.down_closed ρ hρ ∅ (Finset.empty_subset ρ)

/-! ## Section 2: Satisfiable formulas and monotonicity in `k` -/

/-- **Satisfiable formulas are k-consistent for every `k`**: the restrictions of a satisfying
assignment to at most `k` variables form a k-consistent family. -/
theorem kconsistent_of_sat {F : CNF n} {α : Fin n → Bool} (hα : F.eval α) (k : ℕ) :
    HasKConsistentFamily F k := by
  refine ⟨{ρ | (∀ ℓ ∈ ρ, α ℓ.1 = ℓ.2) ∧ ρ.card ≤ k}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨∅, by simp⟩
  · rintro ρ ⟨hρ, -⟩ ℓ hℓ hneg
    have h1 := hρ ℓ hℓ
    have h2 := hρ _ hneg
    rcases ℓ with ⟨v, b⟩
    simp only [ResLiteral.neg] at h1 h2
    rw [h1] at h2
    cases b <;> simp at h2
  · rintro ρ ⟨-, hρ⟩
    exact hρ
  · rintro ρ ⟨hρ, hcard⟩ σ hσ
    exact ⟨fun ℓ hℓ => hρ ℓ (hσ hℓ), le_trans (Finset.card_le_card hσ) hcard⟩
  · rintro ρ ⟨hρ, -⟩ hlt x
    refine ⟨insert (x, α x) ρ, ⟨?_, ?_⟩, Finset.subset_insert _ _, ?_⟩
    · intro ℓ hℓ
      rcases Finset.mem_insert.mp hℓ with rfl | hℓ
      · rfl
      · exact hρ ℓ hℓ
    · exact le_trans (Finset.card_insert_le _ _) hlt
    · cases hx : α x
      · exact Or.inr (by simp)
      · exact Or.inl (by simp)
  · rintro ρ ⟨hρ, -⟩ C hC hfal
    rcases hα C hC with ⟨ℓ, hℓ, hval⟩
    have h := hρ _ (hfal ℓ hℓ)
    rcases ℓ with ⟨v, b⟩
    simp only [ResLiteral.neg] at h hval
    rw [hval] at h
    cases b <;> simp at h

/-- The k-consistency refuter is **sound**: it only rejects unsatisfiable formulas. -/
theorem KConsistencyRefutes.isUnsat {F : CNF n} {k : ℕ} (h : KConsistencyRefutes F k) :
    F.IsUnsat :=
  fun _ hα => h (kconsistent_of_sat hα k)

/-- k-consistency is monotone: a k-consistent family yields a j-consistent family for `j ≤ k`. -/
theorem HasKConsistentFamily.mono {F : CNF n} {j k : ℕ} (hjk : j ≤ k)
    (h : HasKConsistentFamily F k) : HasKConsistentFamily F j := by
  obtain ⟨H, hH⟩ := h
  refine ⟨{ρ | ρ ∈ H ∧ ρ.card ≤ j}, ⟨∅, hH.empty_mem, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ρ ⟨hρ, -⟩
    exact hH.consistent ρ hρ
  · rintro ρ ⟨-, hρ⟩
    exact hρ
  · rintro ρ ⟨hρ, hcard⟩ σ hσ
    exact ⟨hH.down_closed ρ hρ σ hσ, le_trans (Finset.card_le_card hσ) hcard⟩
  · rintro ρ ⟨hρ, -⟩ hlt x
    obtain ⟨ρ', hρ', hsub, hdef⟩ := hH.forth ρ hρ (lt_of_lt_of_le hlt hjk) x
    have key : ∀ b : Bool, (x, b) ∈ ρ' →
        ∃ ρ'' ∈ {ρ | ρ ∈ H ∧ ρ.card ≤ j}, ρ ⊆ ρ'' ∧ Defines ρ'' x := by
      intro b hb
      have hins : insert (x, b) ρ ⊆ ρ' := Finset.insert_subset hb hsub
      refine ⟨insert (x, b) ρ, ⟨hH.down_closed ρ' hρ' _ hins,
        le_trans (Finset.card_insert_le _ _) hlt⟩, Finset.subset_insert _ _, ?_⟩
      cases b
      · exact Or.inr (Finset.mem_insert_self _ _)
      · exact Or.inl (Finset.mem_insert_self _ _)
    rcases hdef with h | h
    · exact key true h
    · exact key false h
  · rintro ρ ⟨hρ, -⟩ C hC
    exact hH.not_falsifies ρ hρ C hC

/-! ## Section 3: Atserias–Dalmau soundness: k-consistency ⇒ no resolution refutation of
width `< k` -/

/-- The key invariant: no member of a k-consistent family falsifies a clause derived along a
valid Resolution line sequence all of whose clauses have width `< k`. -/
theorem kconsistent_not_falsifies_lines {F : CNF n} {k : ℕ} {H : Set (PartialAssignment n)}
    (hH : IsKConsistentFamily F k H) {L : List (Clause n)} (hL : ValidLines F L)
    (hw : ∀ C ∈ L, C.width < k) : ∀ C ∈ L, ∀ ρ ∈ H, ¬ Falsifies ρ C := by
  induction L using List.reverseRecOn with
  | nil => intro C hC; simp at hC
  | append_singleton L D ih =>
    rw [ValidLines.snoc_iff] at hL
    have hprev := ih hL.1 (fun C hC => hw C (List.mem_append_left _ hC))
    intro C hC
    rcases List.mem_append.mp hC with h | h
    · exact hprev C h
    · simp only [List.mem_singleton] at h
      subst h
      have hCw : C.width < k := hw C (List.mem_append_right _ (List.mem_singleton_self C))
      rcases hL.2 with hAx | ⟨E, hE, hEC⟩ | ⟨E₁, hE₁, E₂, hE₂, v, rfl⟩
      · exact fun ρ hρ => hH.not_falsifies ρ hρ C hAx
      · exact fun ρ hρ hfal => hprev E hE ρ hρ (hfal.of_subset hEC)
      · intro ρ hρ hfal
        set R := resolvent E₁ E₂ v with hR
        -- restrict `ρ` to the literals it uses to falsify `R`
        have hρ₀ : R.image ResLiteral.neg ∈ H :=
          hH.down_closed ρ hρ _ hfal.image_neg_subset
        have hcard : (R.image ResLiteral.neg).card < k :=
          lt_of_le_of_lt Finset.card_image_le hCw
        obtain ⟨ρ₁, hρ₁, hsub, hdef⟩ := hH.forth _ hρ₀ hcard v
        have hfal₁ : Falsifies ρ₁ R := (falsifies_image_neg R).mono hsub
        rcases hdef with hvt | hvf
        · -- `v` is true: `E₂` is falsified
          refine hprev E₂ hE₂ ρ₁ hρ₁ ?_
          intro ℓ hℓ
          by_cases heq : ℓ = (v, false)
          · subst heq; simpa [ResLiteral.neg] using hvt
          · exact hfal₁ ℓ (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨heq, hℓ⟩))
        · -- `v` is false: `E₁` is falsified
          refine hprev E₁ hE₁ ρ₁ hρ₁ ?_
          intro ℓ hℓ
          by_cases heq : ℓ = (v, true)
          · subst heq; simpa [ResLiteral.neg] using hvf
          · exact hfal₁ ℓ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨heq, hℓ⟩))

/-- **Atserias–Dalmau (2008), soundness direction** [PROVED]: if `F` has a k-consistent family,
then every Resolution refutation of `F` has width at least `k`
(no refutation of width `≤ k - 1` exists). -/
theorem kconsistent_refutation_width_ge {F : CNF n} {k : ℕ} {H : Set (PartialAssignment n)}
    (hH : IsKConsistentFamily F k H) (π : ResProof F ∅) : k ≤ π.proofWidth := by
  by_contra hlt
  push Not at hlt
  have hw : ∀ C ∈ π.lines, C.width < k := fun C hC =>
    lt_of_le_of_lt (le_listWidth_of_mem hC) hlt
  exact kconsistent_not_falsifies_lines hH π.valid hw ∅ π.mem_last ∅ hH.empty_mem
    (falsifies_empty _)

/-- Soundness direction in terms of `minResWidth`: for unsatisfiable `F`, a k-consistent family
forces `k ≤ minResWidth F`. -/
theorem le_minResWidth_of_kconsistent {F : CNF n} {k : ℕ} (hF : F.IsUnsat)
    (h : HasKConsistentFamily F k) : k ≤ minResWidth F := by
  obtain ⟨H, hH⟩ := h
  exact le_minResWidth_of_forall (resolution_refutation_complete _ hF)
    (kconsistent_refutation_width_ge hH)

/-! ## Section 4: Atserias–Dalmau converse: no narrow refutation ⇒ k-consistency -/

/-- `C` is derivable from `F` by a Resolution derivation all of whose clauses have width `< k`. -/
def NarrowDerivable (F : CNF n) (k : ℕ) (C : Clause n) : Prop :=
  ∃ π : ResProof F C, π.proofWidth < k

theorem narrowDerivable_axiom {F : CNF n} {k : ℕ} {C : Clause n} (hC : C ∈ F)
    (hw : C.width < k) : NarrowDerivable F k C :=
  ⟨ResProof.ofAxiom C hC, by
    simp only [ResProof.proofWidth, ResProof.ofAxiom, listWidth, List.foldr_cons,
      List.foldr_nil]
    omega⟩

theorem narrowDerivable_resolve {F : CNF n} {k : ℕ} {C₁ C₂ : Clause n} (v : Fin n)
    (h₁ : NarrowDerivable F k C₁) (h₂ : NarrowDerivable F k C₂)
    (hw : (resolvent C₁ C₂ v).width < k) : NarrowDerivable F k (resolvent C₁ C₂ v) := by
  obtain ⟨σ₁, hσ₁⟩ := h₁
  obtain ⟨σ₂, hσ₂⟩ := h₂
  refine ⟨{ lines := (σ₁.lines ++ σ₂.lines) ++ [resolvent C₁ C₂ v]
            nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
            last_eq := List.getLast_concat
            valid := (σ₁.valid.append σ₂.valid).snoc
              (Or.inr (Or.inr ⟨_, List.mem_append_left _ σ₁.mem_last,
                _, List.mem_append_right _ σ₂.mem_last, v, rfl⟩)) }, ?_⟩
  simp only [ResProof.proofWidth] at hσ₁ hσ₂ ⊢
  rw [listWidth_append, listWidth_append]
  simp only [listWidth, List.foldr_cons, List.foldr_nil] at hσ₁ hσ₂ ⊢
  omega

/-- The canonical family used in the converse: consistent partial assignments of size `≤ k`
falsifying no narrowly derivable clause. -/
def narrowFamily (F : CNF n) (k : ℕ) : Set (PartialAssignment n) :=
  {ρ | IsConsistent ρ ∧ ρ.card ≤ k ∧ ∀ C, NarrowDerivable F k C → ¬ Falsifies ρ C}

theorem isConsistent_insert {ρ : PartialAssignment n} (hρ : IsConsistent ρ) {x : Fin n}
    (hx : ¬ Defines ρ x) (b : Bool) : IsConsistent (insert (x, b) ρ) := by
  have hxb : ∀ c : Bool, (x, c) ∉ ρ := by
    intro c hc
    cases c
    · exact hx (Or.inr hc)
    · exact hx (Or.inl hc)
  intro ℓ hℓ hneg
  rcases Finset.mem_insert.mp hℓ with rfl | hℓ
  · rcases Finset.mem_insert.mp hneg with h | h
    · exact ResLiteral.neg_ne_self _ h
    · exact hxb _ h
  · rcases Finset.mem_insert.mp hneg with h | h
    · have : ℓ = (x, !b) := by
        have := congrArg ResLiteral.neg h
        simpa [ResLiteral.neg] using this
      exact hxb _ (this ▸ hℓ)
    · exact hρ ℓ hℓ h

/-- If `ρ ∪ {(x, b)}` falsifies `C`, then `ρ` falsifies `C` minus the literal `(x, !b)`. -/
theorem falsifies_erase_of_insert {ρ : PartialAssignment n} {C : Clause n} {x : Fin n}
    {b : Bool} (h : Falsifies (insert (x, b) ρ) C) : Falsifies ρ (C.erase (x, !b)) := by
  intro ℓ hℓ
  rcases Finset.mem_erase.mp hℓ with ⟨hne, hℓC⟩
  rcases Finset.mem_insert.mp (h ℓ hℓC) with heq | hmem
  · exfalso
    apply hne
    have := congrArg ResLiteral.neg heq
    simpa [ResLiteral.neg] using this
  · exact hmem

/-- **Atserias–Dalmau (2008), converse direction** [PROVED]: if `F` has width `< k` and no
Resolution refutation of width `< k`, then `F` has a k-consistent family. -/
theorem kconsistent_of_no_narrow_refutation {F : CNF n} {k : ℕ} (hFw : F.width < k)
    (h : ∀ π : ResProof F ∅, k ≤ π.proofWidth) : IsKConsistentFamily F k (narrowFamily F k) := by
  refine ⟨⟨∅, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ; exact absurd hℓ (Finset.notMem_empty ℓ)
  · simp
  · intro C ⟨π, hπ⟩ hfal
    have hC := eq_empty_of_falsifies_empty hfal
    subst hC
    exact absurd (h π) (not_le.mpr hπ)
  · rintro ρ ⟨hρ, -, -⟩; exact hρ
  · rintro ρ ⟨-, hρ, -⟩; exact hρ
  · rintro ρ ⟨hc, hcard, hρ⟩ σ hσ
    exact ⟨fun ℓ hℓ hneg => hc ℓ (hσ hℓ) (hσ hneg), le_trans (Finset.card_le_card hσ) hcard,
      fun C hC hfal => hρ C hC (hfal.mono hσ)⟩
  · rintro ρ ⟨hc, hcard, hρ⟩ hlt x
    by_cases hd : Defines ρ x
    · exact ⟨ρ, ⟨hc, hcard, hρ⟩, Finset.Subset.refl ρ, hd⟩
    have hmem : ∀ b : Bool, (∀ C, NarrowDerivable F k C → ¬ Falsifies (insert (x, b) ρ) C) →
        insert (x, b) ρ ∈ narrowFamily F k := fun b hb =>
      ⟨isConsistent_insert hc hd b, le_trans (Finset.card_insert_le _ _) hlt, hb⟩
    by_cases h0 : ∀ C, NarrowDerivable F k C → ¬ Falsifies (insert (x, false) ρ) C
    · exact ⟨_, hmem false h0, Finset.subset_insert _ _, Or.inr (Finset.mem_insert_self _ _)⟩
    by_cases h1 : ∀ C, NarrowDerivable F k C → ¬ Falsifies (insert (x, true) ρ) C
    · exact ⟨_, hmem true h1, Finset.subset_insert _ _, Or.inl (Finset.mem_insert_self _ _)⟩
    exfalso
    push Not at h0 h1
    obtain ⟨C₀, hC₀, hf₀⟩ := h0
    obtain ⟨C₁, hC₁, hf₁⟩ := h1
    have hfR : Falsifies ρ (resolvent C₀ C₁ x) := by
      intro ℓ hℓ
      rcases Finset.mem_union.mp hℓ with h | h
      · exact falsifies_erase_of_insert hf₀ ℓ h
      · exact falsifies_erase_of_insert hf₁ ℓ h
    have hRw : (resolvent C₀ C₁ x).width < k := lt_of_le_of_lt hfR.width_le hlt
    exact hρ _ (narrowDerivable_resolve x hC₀ hC₁ hRw) hfR
  · rintro ρ ⟨-, -, hρ⟩ C hC
    exact hρ C (narrowDerivable_axiom hC (lt_of_le_of_lt (Clause.width_le_cnf_width hC) hFw))

/-- **Atserias–Dalmau (2008) characterization** [PROVED]: for `F` of width `< k`,
`F` has a k-consistent family iff every Resolution refutation of `F` has width `≥ k`. -/
theorem hasKConsistentFamily_iff_no_narrow_refutation {F : CNF n} {k : ℕ} (hFw : F.width < k) :
    HasKConsistentFamily F k ↔ ∀ π : ResProof F ∅, k ≤ π.proofWidth :=
  ⟨fun ⟨_, hH⟩ => kconsistent_refutation_width_ge hH,
    fun h => ⟨_, kconsistent_of_no_narrow_refutation hFw h⟩⟩

/-- **Atserias–Dalmau characterization via `minResWidth`** [PROVED]: for unsatisfiable `F` of
width `< k`, `F` has a k-consistent family iff `k ≤ minResWidth F`. -/
theorem hasKConsistentFamily_iff_le_minResWidth {F : CNF n} {k : ℕ} (hF : F.IsUnsat)
    (hFw : F.width < k) : HasKConsistentFamily F k ↔ k ≤ minResWidth F := by
  rw [hasKConsistentFamily_iff_no_narrow_refutation hFw]
  exact ⟨le_minResWidth_of_forall (resolution_refutation_complete _ hF),
    fun hk π => le_trans hk (minResWidth_le_of_proof π)⟩

/-- Contrapositive of soundness [PROVED]: if an unsatisfiable `F` has a refutation of width
`< k`, then the k-consistency refuter rejects `F`. -/
theorem kconsistencyRefutes_of_minResWidth_lt {F : CNF n} {k : ℕ} (hF : F.IsUnsat)
    (h : minResWidth F < k) : KConsistencyRefutes F k :=
  fun hk => absurd (le_minResWidth_of_kconsistent hF hk) (not_le.mpr h)

/-! ## Section 5: The barrier — Tseitin formulas on expanders -/

/-- **Tseitin formulas on expanding graphs are k-consistent** [PROVED]: if `G` is connected,
the total charge is odd, every `U` with `(V / 2) / 2 < |U| ≤ V / 2` has edge boundary `≥ e`,
and `maxDeg G < e`, then `TseitinCNF G χ` has a k-consistent family for every `k ≤ e`.
Proof: `tseitin_minResWidth_ge_expansion` plus the Atserias–Dalmau converse. -/
theorem tseitin_hasKConsistentFamily {V m : ℕ} (G : TseitinGraph V m) (hconn : G.IsConnected)
    (χ : Fin V → Bool) (hV : 2 ≤ V)
    (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1)
    (e : ℕ)
    (hexp : ∀ U : Finset (Fin V), (V / 2) / 2 < U.card → U.card ≤ V / 2 →
      e ≤ (G.edgeBoundary U).card)
    (hdeg : G.maxDeg < e) {k : ℕ} (hk : k ≤ e) :
    HasKConsistentFamily (TseitinCNF G χ) k := by
  have hunsat := tseitin_unsat G χ hodd
  have hw : (TseitinCNF G χ).width < e := lt_of_le_of_lt (tseitin_width_le_maxDeg G χ) hdeg
  exact ((hasKConsistentFamily_iff_le_minResWidth hunsat hw).mpr
    (tseitin_minResWidth_ge_expansion G hconn χ hV hodd e hexp)).mono hk

/-- **The local-consistency barrier for Tseitin formulas** [BARRIER, PROVED]: under the
hypotheses of `tseitin_hasKConsistentFamily`, `TseitinCNF G χ` is unsatisfiable, yet the
k-consistency refuter does *not* reject it for any `k ≤ e`. Hence any refutation procedure that
only rejects when strong k-consistency fails needs `k > e`. -/
theorem tseitin_no_kconsistency_refutation {V m : ℕ} (G : TseitinGraph V m)
    (hconn : G.IsConnected) (χ : Fin V → Bool) (hV : 2 ≤ V)
    (hodd : (Finset.univ.filter (fun v => χ v = true)).card % 2 = 1)
    (e : ℕ)
    (hexp : ∀ U : Finset (Fin V), (V / 2) / 2 < U.card → U.card ≤ V / 2 →
      e ≤ (G.edgeBoundary U).card)
    (hdeg : G.maxDeg < e) {k : ℕ} (hk : k ≤ e) :
    (TseitinCNF G χ).IsUnsat ∧ ¬ KConsistencyRefutes (TseitinCNF G χ) k :=
  ⟨tseitin_unsat G χ hodd,
    fun h => h (tseitin_hasKConsistentFamily G hconn χ hV hodd e hexp hdeg hk)⟩

/-! ## Section 6: Explicit witnesses -/

/-- The *local* condition: a consistent partial assignment of size `≤ k` falsifying no clause
of `F`. -/
def IsLocallyConsistent (F : CNF n) (k : ℕ) (ρ : PartialAssignment n) : Prop :=
  IsConsistent ρ ∧ ρ.card ≤ k ∧ ∀ C ∈ F, ¬ Falsifies ρ C

instance (F : CNF n) (k : ℕ) (ρ : PartialAssignment n) :
    Decidable (IsLocallyConsistent F k ρ) := by
  unfold IsLocallyConsistent; infer_instance

/-- The family of all locally consistent partial assignments of size `≤ k`. -/
def localFamily (F : CNF n) (k : ℕ) : Set (PartialAssignment n) :=
  {ρ | IsLocallyConsistent F k ρ}

/-- A finite check certifying that `localFamily F k` is a k-consistent family: it suffices
that `∅ ∉ F` and every locally consistent `ρ` of size `j < k` extends to every variable. -/
theorem isKConsistentFamily_localFamily {F : CNF n} {k : ℕ} (hF : (∅ : Clause n) ∉ F)
    (hforth : ∀ j < k, ∀ ρ ∈ (Finset.univ : Finset (ResLiteral n)).powersetCard j,
      IsLocallyConsistent F k ρ → ∀ x : Fin n, ∃ b : Bool,
        IsLocallyConsistent F k (insert (x, b) ρ)) :
    IsKConsistentFamily F k (localFamily F k) := by
  refine ⟨⟨∅, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ hℓ; exact absurd hℓ (Finset.notMem_empty ℓ)
  · simp
  · intro C hC hfal
    exact hF (eq_empty_of_falsifies_empty hfal ▸ hC)
  · rintro ρ ⟨hρ, -, -⟩; exact hρ
  · rintro ρ ⟨-, hρ, -⟩; exact hρ
  · rintro ρ ⟨hc, hcard, hρ⟩ σ hσ
    exact ⟨fun ℓ hℓ hneg => hc ℓ (hσ hℓ) (hσ hneg), le_trans (Finset.card_le_card hσ) hcard,
      fun C hC hfal => hρ C hC (hfal.mono hσ)⟩
  · intro ρ hρ hlt x
    obtain ⟨b, hb⟩ := hforth ρ.card hlt ρ
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ ρ, rfl⟩) hρ x
    refine ⟨insert (x, b) ρ, hb, Finset.subset_insert _ _, ?_⟩
    cases b
    · exact Or.inr (Finset.mem_insert_self _ _)
    · exact Or.inl (Finset.mem_insert_self _ _)
  · rintro ρ ⟨-, -, hρ⟩; exact hρ

/-- The complete graph `K₄` with edges `01, 02, 03, 12, 13, 23`. -/
def K4 : TseitinGraph 4 6 where
  ends := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  loopless := by decide

/-- Odd charge on `K₄`: only vertex `0` is charged. -/
def oddChargeK4 : Fin 4 → Bool := fun v => decide (v = 0)

theorem oddChargeK4_odd : (Finset.univ.filter (fun v => oddChargeK4 v = true)).card % 2 = 1 := by
  decide

theorem K4_maxDeg : K4.maxDeg = 3 := by decide

theorem K4_expansion : ∀ U : Finset (Fin 4), (4 / 2) / 2 < U.card → U.card ≤ 4 / 2 →
    4 ≤ (K4.edgeBoundary U).card := by
  decide

theorem K4_isConnected : K4.IsConnected :=
  K4.isConnected_of_boundary_pos (by decide)

/-- **The barrier on `K₄`** [PROVED]: the Tseitin formula on `K₄` with odd charge is
unsatisfiable, has width at most `3`, yet admits a k-consistent family for every `k ≤ 4`
(so it has no Resolution refutation of width `< 4`, and the 4-consistency refuter does not
reject it). Derived from `tseitin_hasKConsistentFamily` with expansion bound `e = 4`. -/
theorem K4_tseitin_barrier :
    (TseitinCNF K4 oddChargeK4).IsUnsat ∧
      ∀ k ≤ 4, HasKConsistentFamily (TseitinCNF K4 oddChargeK4) k :=
  ⟨tseitin_unsat _ _ oddChargeK4_odd, fun _ hk =>
    tseitin_hasKConsistentFamily K4 K4_isConnected oddChargeK4 (by decide) oddChargeK4_odd 4
      K4_expansion (by rw [K4_maxDeg]; decide) hk⟩

end ComplexityTheory.LocalConsistency
