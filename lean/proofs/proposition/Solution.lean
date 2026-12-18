import Target
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Set.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.WLOG

open ArcherCycle321

-- Helper: Dyck words of semilength m (lists of Bool of length 2*m, balanced, nonneg prefix sums)
def dyckBal : List Bool → ℤ
  | [] => 0
  | true :: t => 1 + dyckBal t
  | false :: t => -1 + dyckBal t

lemma dyckBal_append (a b : List Bool) : dyckBal (a ++ b) = dyckBal a + dyckBal b := by
  induction a with
  | nil => simp [dyckBal]
  | cons x t ih => cases x <;> simp [dyckBal, ih] <;> ring

def IsDyck (w : List Bool) : Prop :=
  dyckBal w = 0 ∧ ∀ p, p <+: w → 0 ≤ dyckBal p

noncomputable def dyckWords (m : ℕ) : Finset (List Bool) :=
  letI := Classical.decPred IsDyck
  ((Finset.univ : Finset (Fin (2 * m) → Bool)).image List.ofFn).filter IsDyck

lemma mem_dyckWords (m : ℕ) (w : List Bool) :
    w ∈ dyckWords m ↔ w.length = 2 * m ∧ IsDyck w := by
  classical
  simp only [dyckWords, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨f, rfl⟩, hd⟩
    exact ⟨List.length_ofFn, hd⟩
  · rintro ⟨hlen, hd⟩
    refine ⟨⟨fun i => w[i.1]'(by omega), ?_⟩, hd⟩
    apply List.ext_getElem (by simp [hlen])
    intro i hi1 hi2
    simp

lemma dyckWords_zero : (dyckWords 0).card = 1 := by
  have h : dyckWords 0 = {[]} := by
    ext w
    rw [mem_dyckWords, Finset.mem_singleton]
    constructor
    · rintro ⟨hlen, _⟩
      exact List.eq_nil_of_length_eq_zero hlen
    · rintro rfl
      refine ⟨rfl, rfl, ?_⟩
      intro p hp
      rw [List.prefix_nil.mp hp]
      simp [dyckBal]
  rw [h, Finset.card_singleton]

lemma dyckBal_parity (w : List Bool) : (dyckBal w + w.length) % 2 = 0 := by
  induction w with
  | nil => simp [dyckBal]
  | cons x t ih =>
    cases x <;> simp only [dyckBal, List.length_cons, Nat.cast_add, Nat.cast_one] <;> omega

lemma dyckBal_eq_zero_even_len {w : List Bool} (h : dyckBal w = 0) : Even w.length := by
  have hp := dyckBal_parity w
  rw [h, zero_add] at hp
  exact ⟨w.length / 2, by omega⟩

lemma isDyck_concat {a b : List Bool} (ha : IsDyck a) (hb : IsDyck b) :
    IsDyck (true :: a ++ false :: b) := by
  constructor
  · have hcat : true :: a ++ false :: b = [true] ++ a ++ [false] ++ b := by simp [List.cons_append]
    rw [hcat]
    simp only [dyckBal_append, dyckBal, ha.1, hb.1]
    ring
  · intro p hp
    cases p with
    | nil => simp [dyckBal]
    | cons x t =>
      simp only [List.cons_append, List.cons_prefix_cons] at hp
      rcases hp with ⟨rfl, ht⟩
      rcases ht with ⟨q, hq⟩
      by_cases hle : t.length ≤ a.length
      · have hta : t <+: a := ⟨a.drop t.length, by
          have htake : a.take t.length = t := by
            have := congrArg (List.take t.length) hq
            rw [List.take_left, List.take_append_of_le_length hle] at this
            exact this.symm
          conv_rhs => rw [← List.take_append_drop t.length a]
          rw [htake]⟩
        have := ha.2 t hta
        have h1 : dyckBal (true :: t) = 1 + dyckBal t := rfl
        rw [h1]; omega
      · let r := t.drop a.length
        have htr : t = a ++ r := by
          have htake : t.take a.length = a := by
            have := congrArg (List.take a.length) hq
            rw [List.take_append_of_le_length (by omega), List.take_left] at this
            exact this
          conv_lhs => rw [← List.take_append_drop a.length t]
          rw [htake]
        have hr : r <+: false :: b := ⟨q, by
          rw [htr, List.append_assoc] at hq
          exact List.append_cancel_left hq⟩
        rw [htr]
        rcases hr with ⟨q', hq'⟩
        cases hr_eq : r with
        | nil =>
          rw [List.append_nil]
          have h1 : dyckBal (true :: a) = 1 + dyckBal a := rfl
          rw [h1, ha.1]; omega
        | cons y u =>
          rw [hr_eq] at hq'
          simp only [List.cons_append, List.cons.injEq] at hq'
          rcases hq' with ⟨rfl, hq'⟩
          have := hb.2 u ⟨q', hq'⟩
          have h1 : dyckBal (true :: (a ++ false :: u)) = 1 + dyckBal (a ++ false :: u) := rfl
          have h2 : dyckBal (false :: u) = -1 + dyckBal u := rfl
          rw [h1, dyckBal_append, h2, ha.1]
          omega

lemma isDyck_decompose {w : List Bool} (hw : IsDyck w) (hne : w ≠ []) :
    ∃! p : List Bool × List Bool,
      IsDyck p.1 ∧ IsDyck p.2 ∧ w = true :: p.1 ++ false :: p.2 := by
  have hfirst : w.head hne = true := by
    cases w with
    | nil => exact absurd rfl hne
    | cons x t =>
      cases x
      · exfalso
        have := hw.2 [false] ⟨t, rfl⟩
        simp [dyckBal] at this
      · rfl
  have hex : ∃ k, 0 < k ∧ k ≤ w.length ∧ dyckBal (w.take k) = 0 :=
    ⟨w.length, List.length_pos_iff.mpr hne, le_rfl, by simpa using hw.1⟩
  let k := Nat.find hex
  have hk_spec : 0 < k ∧ k ≤ w.length ∧ dyckBal (w.take k) = 0 := Nat.find_spec hex
  have hk_min : ∀ j, 0 < j → j < k → dyckBal (w.take j) ≠ 0 := by
    intro j hj1 hj2 h0
    exact Nat.find_min hex hj2 ⟨hj1, by omega, h0⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hk1 : k = 1 := by omega
    cases w with
    | nil => exact hne rfl
    | cons x t =>
      simp only [List.head_cons] at hfirst
      subst hfirst
      have := hk_spec.2.2
      simp [hk1, dyckBal] at this
  have hlast : w[k - 1]'(by omega) = false := by
    have htake : w.take k = w.take (k - 1) ++ [w[k - 1]'(by omega)] := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    have hbal := hk_spec.2.2
    rw [htake, dyckBal_append] at hbal
    have hpos : 0 ≤ dyckBal (w.take (k - 1)) := hw.2 _ (List.take_prefix _ w)
    have hne0 : dyckBal (w.take (k - 1)) ≠ 0 := hk_min (k - 1) (by omega) (by omega)
    cases hx : w[k - 1]'(by omega)
    · rfl
    · rw [hx] at hbal; simp [dyckBal] at hbal; omega
  let a := (w.take (k - 1)).tail
  let b := w.drop k
  have hw_eq : w = true :: a ++ false :: b := by
    have h1 : w = w.take k ++ w.drop k := (List.take_append_drop k w).symm
    have h2 : w.take k = w.take (k - 1) ++ [false] := by
      rw [← hlast]
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact List.take_succ_eq_append_getElem (by omega)
    have h3 : w.take (k - 1) = true :: a := by
      cases w with
      | nil => exact absurd rfl hne
      | cons x t =>
        simp only [List.head_cons] at hfirst
        subst hfirst
        have hkm : k - 1 = (k - 2) + 1 := by omega
        simp [a, hkm]
    rw [h1, h2, h3]
    simp [b]
  have ha : IsDyck a := by
    constructor
    · have h2 : dyckBal (w.take k) = 1 + dyckBal a + (-1) := by
        have : w.take k = [true] ++ a ++ [false] := by
          rw [hw_eq]
          have hlen_a : a.length = k - 2 := by
            simp [a]; omega
          have : ([true] ++ a ++ [false] ++ b).take k = [true] ++ a ++ [false] := by
            rw [List.take_left' (by simp [hlen_a]; omega)]
          simpa using this
        rw [this]; simp [dyckBal_append, dyckBal]
      have := hk_spec.2.2
      omega
    · intro p hp
      rcases hp with ⟨q, hq⟩
      have hlen_p : p.length ≤ k - 2 := by
        have hlen_a : a.length = k - 2 := by simp [a]; omega
        have := congrArg List.length hq
        simp at this; omega
      have hpref : true :: p = w.take (p.length + 1) := by
        rw [hw_eq]
        have : (true :: a ++ false :: b).take (p.length + 1) = true :: (a ++ false :: b).take p.length := rfl
        rw [this, ← hq]
        simp
      have hge0 : 0 ≤ dyckBal (true :: p) := hw.2 _ (hpref ▸ List.take_prefix _ w)
      have hne0 : dyckBal (true :: p) ≠ 0 := by
        rw [hpref]
        exact hk_min (p.length + 1) (by omega) (by omega)
      simp only [dyckBal] at hge0 hne0
      omega
  have hb : IsDyck b := by
    constructor
    · have h1 := hw.1
      rw [show w = w.take k ++ b from (List.take_append_drop k w).symm, dyckBal_append, hk_spec.2.2] at h1
      omega
    · intro p hp
      have hpref : w.take k ++ p <+: w := by
        rcases hp with ⟨q, hq⟩
        exact ⟨q, by rw [List.append_assoc, hq, List.take_append_drop]⟩
      have := hw.2 _ hpref
      rw [dyckBal_append, hk_spec.2.2, zero_add] at this
      exact this
  refine ⟨(a, b), ⟨ha, hb, hw_eq⟩, ?_⟩
  rintro ⟨a', b'⟩ ⟨ha', hb', hw'⟩
  have hlen_eq : a'.length + 2 = k := by
    have hzero : dyckBal (w.take (a'.length + 2)) = 0 := by
      rw [hw']
      have : (true :: a' ++ false :: b').take (a'.length + 2) = [true] ++ a' ++ [false] := by
        have h1 : true :: a' ++ false :: b' = ([true] ++ a' ++ [false]) ++ b' := by simp
        rw [h1, List.take_left' (by simp)]
      rw [this]; simp [dyckBal_append, dyckBal, ha'.1]
    have hle : k ≤ a'.length + 2 := Nat.find_min' hex ⟨by omega, by
      have := congrArg List.length hw'; simp at this; omega, hzero⟩
    by_contra hne'
    have hlt : k < a'.length + 2 := by omega
    have htake : w.take k = true :: a'.take (k - 1) := by
      rw [hw']
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1]
      simp [List.take_append_of_le_length (show k - 1 ≤ a'.length by omega)]
    have hbal := hk_spec.2.2
    rw [htake] at hbal
    simp only [dyckBal] at hbal
    have := ha'.2 (a'.take (k - 1)) (List.take_prefix _ a')
    omega
  have ha_eq : a' = a := by
    have h1 : true :: a' = w.take (k - 1) := by
      rw [hw']
      have : k - 1 = a'.length + 1 := by omega
      rw [this]
      simp [List.take_append_of_le_length (le_refl a'.length)]
    have : a' = (w.take (k - 1)).tail := by rw [← h1]; rfl
    exact this
  have hb_eq : b' = b := by
    have : w.drop k = b' := by
      rw [hw']
      have h1 : true :: a' ++ false :: b' = ([true] ++ a' ++ [false]) ++ b' := by simp
      rw [h1, List.drop_left' (by simp; omega)]
    exact this.symm
  exact Prod.ext ha_eq hb_eq

lemma card_dyckWords (m : ℕ) : (dyckWords m).card = catalan m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simpa [catalan_zero] using dyckWords_zero
    | succ m =>
      rw [catalan_succ]
      let S : Finset (Σ i : Fin (m + 1), List Bool × List Bool) :=
        Finset.univ.sigma fun i : Fin (m + 1) => dyckWords i.1 ×ˢ dyckWords (m - i.1)
      have hcardS : S.card = ∑ i : Fin (m + 1), catalan i * catalan (m - i) := by
        rw [Finset.card_sigma]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.card_product, ih i.1 (by omega), ih (m - i.1) (by omega)]
      rw [← hcardS]
      have hne_of_mem : ∀ w ∈ dyckWords (m + 1), w ≠ [] := by
        intro w hw hnil
        have := ((mem_dyckWords _ _).mp hw).1
        simp [hnil] at this
      refine Finset.card_bij (fun w hw =>
        let hdec := isDyck_decompose ((mem_dyckWords _ _).mp hw).2 (hne_of_mem w hw)
        let p := Classical.choose hdec.exists
        have hp : IsDyck p.1 ∧ IsDyck p.2 ∧ w = true :: p.1 ++ false :: p.2 := Classical.choose_spec hdec.exists
        ⟨⟨p.1.length / 2, by
          have hwlen : w.length = 2 * (m + 1) := ((mem_dyckWords _ _).mp hw).1
          have hlen := congrArg List.length hp.2.2
          simp only [List.length_cons, List.length_append] at hlen
          omega⟩, p⟩) ?_ ?_ ?_
      · intro w hw
        simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product]
        set hdec := isDyck_decompose ((mem_dyckWords _ _).mp hw).2 (hne_of_mem w hw)
        set p := Classical.choose hdec.exists
        have hp : IsDyck p.1 ∧ IsDyck p.2 ∧ w = true :: p.1 ++ false :: p.2 := Classical.choose_spec hdec.exists
        have hwlen : w.length = 2 * (m + 1) := ((mem_dyckWords _ _).mp hw).1
        have hlen := congrArg List.length hp.2.2
        simp only [List.length_cons, List.length_append] at hlen
        have heven1 : Even p.1.length := dyckBal_eq_zero_even_len hp.1.1
        rcases heven1 with ⟨k1, hk1⟩
        rw [mem_dyckWords, mem_dyckWords]
        refine ⟨⟨by omega, hp.1⟩, ⟨by omega, hp.2.1⟩⟩
      · intro w1 hw1 w2 hw2 heq
        have hp1 := Classical.choose_spec (isDyck_decompose ((mem_dyckWords _ _).mp hw1).2 (hne_of_mem w1 hw1)).exists
        have hp2 := Classical.choose_spec (isDyck_decompose ((mem_dyckWords _ _).mp hw2).2 (hne_of_mem w2 hw2)).exists
        have hpair : Classical.choose (isDyck_decompose ((mem_dyckWords _ _).mp hw1).2 (hne_of_mem w1 hw1)).exists =
          Classical.choose (isDyck_decompose ((mem_dyckWords _ _).mp hw2).2 (hne_of_mem w2 hw2)).exists :=
          eq_of_heq (Sigma.ext_iff.mp heq).2
        rw [hp1.2.2, hp2.2.2, hpair]
      · intro s hs
        simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
          mem_dyckWords] at hs
        rcases s with ⟨i, ⟨a, b⟩⟩
        rcases hs with ⟨⟨ha_len, ha⟩, ⟨hb_len, hb⟩⟩
        let w := true :: a ++ false :: b
        have hw : w ∈ dyckWords (m + 1) := by
          rw [mem_dyckWords]
          refine ⟨?_, isDyck_concat ha hb⟩
          simp [w, ha_len, hb_len]; omega
        refine ⟨w, hw, ?_⟩
        set hdec := isDyck_decompose ((mem_dyckWords _ _).mp hw).2 (hne_of_mem w hw)
        have huniq : Classical.choose hdec.exists = (a, b) := by
          have hp := Classical.choose_spec hdec.exists
          exact hdec.unique hp ⟨ha, hb, rfl⟩
        apply Sigma.ext
        · ext; simp [huniq, ha_len]
        · exact heq_of_eq huniq

lemma card_dyckWords_eq_choose (m : ℕ) :
    (dyckWords m).card = Nat.choose (2 * m) m / (m + 1) := by
  rw [card_dyckWords, catalan_eq_centralBinom_div, Nat.centralBinom]

-- Valid (positions, values) pairs
def validPairs (m : ℕ) : Finset (Finset ℕ × Finset ℕ) :=
  ((Finset.Icc 1 m).powerset.sigma fun positions =>
      (Finset.Icc 1 m).powersetCard positions.card).map
    ⟨fun s => (s.1, s.2), fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by cases h; rfl⟩
  |>.filter fun pv => (pv.1.sort.zip pv.2.sort).all (fun pair => decide (pair.1 < pair.2))

lemma mem_validPairs (m : ℕ) (P V : Finset ℕ) :
    (P, V) ∈ validPairs m ↔
      P ⊆ Finset.Icc 1 m ∧ V ⊆ Finset.Icc 1 m ∧ P.card = V.card ∧
      (P.sort.zip V.sort).all (fun pair => decide (pair.1 < pair.2)) := by
  simp only [validPairs, Finset.mem_filter, Finset.mem_map, Finset.mem_sigma,
    Finset.mem_powerset, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨⟨P', V'⟩, ⟨hP, hV, hcard⟩, hEq⟩, hall⟩
    cases hEq
    exact ⟨hP, hV, hcard.symm, hall⟩
  · rintro ⟨hP, hV, hcard, hall⟩
    exact ⟨⟨⟨P, V⟩, ⟨hP, hV, hcard.symm⟩, rfl⟩, hall⟩

lemma finset_sort_pairwise_lt (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  have hne : (S.sort (· ≤ ·)).Pairwise (· ≠ ·) := Finset.sort_nodup S (· ≤ ·)
  exact (hle.and hne).imp fun ⟨h1, h2⟩ => lt_of_le_of_ne h1 h2

lemma finset_card_filter_eq_sort_countP (S : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (S.filter p).card = (List.range S.card).countP (fun r => decide (p (S.sort.getD r 0))) := by
  have hlenS : S.sort.length = S.card := Finset.length_sort (r := (· ≤ ·))
  have hnodup : (S.sort.filter (fun x => decide (p x))).Nodup :=
    (Finset.sort_nodup S (· ≤ ·)).filter _
  have htoFinset : (S.sort.filter (fun x => decide (p x))).toFinset = S.filter p := by
    ext x
    simp
  have h1 : (S.filter p).card = (S.sort.filter (fun x => decide (p x))).length := by
    rw [← htoFinset, List.toFinset_card_of_nodup hnodup]
  rw [h1, ← List.countP_eq_length_filter]
  have h2 : S.sort = (List.range S.card).map (fun r => S.sort.getD r 0) := by
    apply List.ext_getElem (by simp [hlenS])
    intro i hi1 hi2
    simp [List.getElem?_eq_getElem hi1]
  conv_lhs => rw [h2]
  rw [List.countP_map]
  rfl

lemma sort_zip_all_lt_iff {m : ℕ} {P V : Finset ℕ} (hcard : P.card = V.card)
    (hP : P ⊆ Finset.Icc 1 m) (hV : V ⊆ Finset.Icc 1 m) :
    ((P.sort.zip V.sort).all (fun pair => decide (pair.1 < pair.2)) = true) ↔
      ∀ k, 1 ≤ k → k ≤ m → (V.filter (· ≤ k)).card ≤ (P.filter (· < k)).card := by
  have hlenP : P.sort.length = P.card := Finset.length_sort (r := (· ≤ ·))
  have hlenV : V.sort.length = V.card := Finset.length_sort (r := (· ≤ ·))
  have hltP : P.sort.Pairwise (· < ·) := finset_sort_pairwise_lt P
  have hltV : V.sort.Pairwise (· < ·) := finset_sort_pairwise_lt V
  have hall_iff : ((P.sort.zip V.sort).all (fun pair => decide (pair.1 < pair.2)) = true) ↔
      ∀ r (hr : r < P.card), P.sort[r]'(by omega) < V.sort[r]'(by omega) := by
    rw [List.all_eq_true]
    constructor
    · intro h r hr
      have hmem : (P.sort[r]'(by omega), V.sort[r]'(by omega)) ∈ P.sort.zip V.sort := by
        rw [List.mem_iff_getElem]
        exact ⟨r, by rw [List.length_zip, hlenP, hlenV, hcard, min_self]; omega, by simp⟩
      simpa using h _ hmem
    · intro h pair hpair
      rw [List.mem_iff_getElem] at hpair
      rcases hpair with ⟨r, hr, rfl⟩
      simp only [List.length_zip, hlenP, hlenV, hcard, min_self] at hr
      simpa using h r (by omega)
  rw [hall_iff]
  constructor
  · intro h k _ _
    rw [finset_card_filter_eq_sort_countP V (· ≤ k), finset_card_filter_eq_sort_countP P (· < k), ← hcard]
    apply List.countP_mono_left
    intro r hr
    simp only [List.mem_range] at hr
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : r < V.sort.length),
      List.getElem?_eq_getElem (by omega : r < P.sort.length), Option.getD_some, decide_eq_true_eq]
    intro hle
    exact lt_of_lt_of_le (h r hr) hle
  · intro h r hr
    let k := V.sort[r]'(by omega)
    have hk_mem : k ∈ V := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
    have hk_icc : 1 ≤ k ∧ k ≤ m := Finset.mem_Icc.mp (hV hk_mem)
    have hVk : r + 1 ≤ (V.filter (· ≤ k)).card := by
      have hsub : (Finset.range (r + 1)).image (fun j => V.sort.getD j 0) ⊆ V.filter (· ≤ k) := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨j, hj, rfl⟩
        rw [Finset.mem_range] at hj
        have hjV : j < V.sort.length := by omega
        rw [List.getD_eq_getElem _ _ hjV, Finset.mem_filter]
        refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hjV), ?_⟩
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (List.pairwise_iff_getElem.mp hltV j r hjV (by omega) hlt)
      have hinj : Set.InjOn (fun j => V.sort.getD j 0) (Finset.range (r + 1)) := by
        intro i hi j hj hij
        simp only [Finset.mem_coe, Finset.mem_range] at hi hj
        dsimp only at hij
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact absurd hij (ne_of_lt (List.pairwise_iff_getElem.mp hltV i j (by omega) (by omega) hlt))
        · exact absurd hij (ne_of_gt (List.pairwise_iff_getElem.mp hltV j i (by omega) (by omega) hgt))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hle
      exact hle
    have hPk : r + 1 ≤ (P.filter (· < k)).card := le_trans hVk (h k hk_icc.1 hk_icc.2)
    by_contra hge
    push_neg at hge
    have hsubP : P.filter (· < k) ⊆ (Finset.range r).image (fun j => P.sort.getD j 0) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx_sort : x ∈ P.sort := (Finset.mem_sort (· ≤ ·)).mpr hx.1
      rw [List.mem_iff_getElem] at hx_sort
      rcases hx_sort with ⟨j, hj, rfl⟩
      rw [Finset.mem_image]
      refine ⟨j, Finset.mem_range.mpr ?_, by rw [List.getD_eq_getElem _ _ hj]⟩
      by_contra hjr
      push_neg at hjr
      rcases eq_or_lt_of_le hjr with rfl | hlt
      · omega
      · have := List.pairwise_iff_getElem.mp hltP r j (by omega) hj hlt
        omega
    have hcard_le := Finset.card_le_card hsubP
    have himg_le := Finset.card_image_le (f := fun j => P.sort.getD j 0) (s := Finset.range r)
    simp only [Finset.card_range] at himg_le
    omega

-- Helper for splitting List.range' 1 m
lemma range'_one_split {j m : ℕ} (hj : j ≤ m) :
    List.range' 1 m = List.range' 1 j ++ List.range' (j + 1) (m - j) := by
  have h := List.range'_append (s := 1) (m := j) (n := m - j) (step := 1)
  simp only [one_mul, show j + (m - j) = m by omega, show 1 + j = j + 1 by omega] at h
  exact h.symm

lemma range'_one_split_elem {i m : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    List.range' 1 m = List.range' 1 (i - 1) ++ i :: List.range' (i + 1) (m - i) := by
  rw [range'_one_split (show i - 1 ≤ m by omega)]
  have h1 : i - 1 + 1 = i := by omega
  have h2 : m - (i - 1) = (m - i) + 1 := by omega
  rw [h1, h2, List.range'_succ]

-- Bijection validPairs m ↔ dyckWords m
def pairToDyck (m : ℕ) (pv : Finset ℕ × Finset ℕ) : List Bool :=
  (List.range' 1 m).flatMap fun i => [decide (i ∉ pv.2), decide (i ∈ pv.1)]

lemma pairToDyck_length (m : ℕ) (P V : Finset ℕ) :
    (pairToDyck m (P, V)).length = 2 * m := by
  simp [pairToDyck, List.length_flatMap]; omega

lemma pairToDyck_take_even (m : ℕ) (P V : Finset ℕ) {j : ℕ} (hj : j ≤ m) :
    (pairToDyck m (P, V)).take (2 * j) =
      (List.range' 1 j).flatMap fun i => [decide (i ∉ V), decide (i ∈ P)] := by
  simp only [pairToDyck]
  rw [range'_one_split hj, List.flatMap_append]
  have hlen : ((List.range' 1 j).flatMap fun i => [decide (i ∉ V), decide (i ∈ P)]).length = 2 * j := by
    simp [List.length_flatMap]; omega
  rw [List.take_left' hlen]

lemma pairToDyck_getElem_even (m : ℕ) (P V : Finset ℕ) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    (pairToDyck m (P, V))[2 * (i - 1)]'(by rw [pairToDyck_length]; omega) = decide (i ∉ V) := by
  have hlenk : ((List.range' 1 (i - 1)).flatMap fun j => [decide (j ∉ V), decide (j ∈ P)]).length = 2 * (i - 1) := by
    simp [List.length_flatMap]; omega
  simp only [pairToDyck, range'_one_split_elem hi1 him, List.flatMap_append, List.flatMap_cons]
  rw [List.getElem_append_right (by omega)]
  simp only [List.cons_append, List.nil_append, hlenk, Nat.sub_self, List.getElem_cons_zero]

lemma pairToDyck_getElem_odd (m : ℕ) (P V : Finset ℕ) {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    (pairToDyck m (P, V))[2 * (i - 1) + 1]'(by rw [pairToDyck_length]; omega) = decide (i ∈ P) := by
  have hlenk : ((List.range' 1 (i - 1)).flatMap fun j => [decide (j ∉ V), decide (j ∈ P)]).length = 2 * (i - 1) := by
    simp [List.length_flatMap]; omega
  simp only [pairToDyck, range'_one_split_elem hi1 him, List.flatMap_append, List.flatMap_cons]
  rw [List.getElem_append_right (by omega)]
  have hsub : 2 * (i - 1) + 1 - ((List.range' 1 (i - 1)).flatMap fun j => [decide (j ∉ V), decide (j ∈ P)]).length = 1 := by omega
  simp only [List.cons_append, List.nil_append, hsub, List.getElem_cons_succ, List.getElem_cons_zero]

lemma pairToDyck_take_odd (m : ℕ) (P V : Finset ℕ) {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (pairToDyck m (P, V)).take (2 * (k - 1) + 1) =
      ((List.range' 1 (k - 1)).flatMap fun i => [decide (i ∉ V), decide (i ∈ P)]) ++
        [decide (k ∉ V)] := by
  rw [List.take_succ_eq_append_getElem (by rw [pairToDyck_length]; omega)]
  rw [pairToDyck_take_even m P V (by omega), pairToDyck_getElem_even m P V hk1 hkm]

lemma card_filter_le_succ (S : Finset ℕ) (k : ℕ) :
    ((S.filter (· ≤ k + 1)).card : ℤ) =
      (S.filter (· ≤ k)).card + if k + 1 ∈ S then 1 else 0 := by
  have hsplit : S.filter (· ≤ k + 1) =
      if k + 1 ∈ S then insert (k + 1) (S.filter (· ≤ k)) else S.filter (· ≤ k) := by
    ext x; split_ifs with hx
    · simp only [Finset.mem_filter, Finset.mem_insert]; constructor
      · rintro ⟨hxS, hle⟩; rcases eq_or_lt_of_le hle with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨hxS, by omega⟩
      · rintro (rfl | ⟨hxS, hle⟩)
        · exact ⟨hx, le_rfl⟩
        · exact ⟨hxS, by omega⟩
    · simp only [Finset.mem_filter]; constructor
      · rintro ⟨hxS, hle⟩
        refine ⟨hxS, ?_⟩
        have : x ≠ k + 1 := fun h => hx (h ▸ hxS)
        omega
      · rintro ⟨hxS, hle⟩; exact ⟨hxS, by omega⟩
  rw [hsplit]
  split_ifs with hx
  · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; ring
  · push_cast; ring

lemma dyckBal_pairToDyck_prefix (m : ℕ) (P V : Finset ℕ) (hP : P ⊆ Finset.Icc 1 m) (hV : V ⊆ Finset.Icc 1 m) (k : ℕ) (hk : k ≤ m) :
    dyckBal ((List.range' 1 k).flatMap fun i => [decide (i ∉ V), decide (i ∈ P)]) =
      2 * ((P.filter (· ≤ k)).card : ℤ) - 2 * ((V.filter (· ≤ k)).card : ℤ) := by
  induction k with
  | zero =>
    have hP0 : P.filter (· ≤ 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx => by
      have := (Finset.mem_Icc.mp (hP hx)).1; omega
    have hV0 : V.filter (· ≤ 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx => by
      have := (Finset.mem_Icc.mp (hV hx)).1; omega
    rw [hP0, hV0]; simp [dyckBal]
  | succ k ih =>
    have hrange : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      have := range'_one_split (j := k) (m := k + 1) (by omega)
      simpa using this
    rw [hrange, List.flatMap_append, dyckBal_append, ih (by omega)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [card_filter_le_succ P k, card_filter_le_succ V k]
    by_cases hp : k + 1 ∈ P <;> by_cases hv : k + 1 ∈ V <;> simp [hp, hv, dyckBal] <;> ring

lemma card_validPairs (m : ℕ) : (validPairs m).card = Nat.choose (2 * m) m / (m + 1) := by
  rw [← card_dyckWords_eq_choose]
  refine Finset.card_bij (fun pv _ => pairToDyck m pv) ?_ ?_ ?_
  · intro ⟨P, V⟩ hpv
    rw [mem_validPairs] at hpv
    rcases hpv with ⟨hP, hV, hcard, hall⟩
    have hpref := (sort_zip_all_lt_iff hcard hP hV).mp hall
    rw [mem_dyckWords]
    refine ⟨pairToDyck_length m P V, ?_, ?_⟩
    · have h1 := dyckBal_pairToDyck_prefix m P V hP hV m le_rfl
      have hPm : P.filter (· ≤ m) = P := Finset.filter_true_of_mem fun x hx => (Finset.mem_Icc.mp (hP hx)).2
      have hVm : V.filter (· ≤ m) = V := Finset.filter_true_of_mem fun x hx => (Finset.mem_Icc.mp (hV hx)).2
      simp only [pairToDyck]
      rw [h1, hPm, hVm, hcard]; ring
    · intro p hp
      rcases hp with ⟨q, hq⟩
      have hplen : p.length ≤ 2 * m := by
        have := congrArg List.length hq
        rw [List.length_append, pairToDyck_length] at this; omega
      have hp_take : p = (pairToDyck m (P, V)).take p.length := by
        rw [← hq, List.take_left]
      rw [hp_take]
      let k := p.length / 2
      by_cases heven : p.length % 2 = 0
      · have h2k : p.length = 2 * k := by omega
        rw [h2k, pairToDyck_take_even m P V (by omega), dyckBal_pairToDyck_prefix m P V hP hV k (by omega)]
        by_cases hk0 : k = 0
        · rw [hk0]
          have hP0 : P.filter (· ≤ 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx => by
            have := (Finset.mem_Icc.mp (hP hx)).1; omega
          have hV0 : V.filter (· ≤ 0) = ∅ := Finset.filter_eq_empty_iff.mpr fun x hx => by
            have := (Finset.mem_Icc.mp (hV hx)).1; omega
          rw [hP0, hV0]; simp
        · have hle1 := hpref k (by omega) (by omega)
          have hle2 : (P.filter (· < k)).card ≤ (P.filter (· ≤ k)).card :=
            Finset.card_le_card (Finset.monotone_filter_right P fun _ _ => le_of_lt)
          omega
      · have h2k1 : p.length = 2 * ((k + 1) - 1) + 1 := by omega
        rw [h2k1, pairToDyck_take_odd m P V (by omega) (by omega), dyckBal_append,
          show k + 1 - 1 = k by omega, dyckBal_pairToDyck_prefix m P V hP hV k (by omega)]
        have hle := hpref (k + 1) (by omega) (by omega)
        have hPk : P.filter (· ≤ k) = P.filter (· < k + 1) := by
          ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
        have hVsplit := card_filter_le_succ V k
        rw [← hPk] at hle
        by_cases hv : k + 1 ∈ V <;> simp [hv, dyckBal] at hVsplit ⊢ <;> omega
  · intro ⟨P1, V1⟩ h1 ⟨P2, V2⟩ h2 heq
    rw [mem_validPairs] at h1 h2
    have hget : ∀ i, 1 ≤ i → i ≤ m →
        (i ∉ V1 ↔ i ∉ V2) ∧ (i ∈ P1 ↔ i ∈ P2) := by
      intro i hi1 him
      have e0 := congrArg (fun l => l[2 * (i - 1)]?) heq
      have e1 := congrArg (fun l => l[2 * (i - 1) + 1]?) heq
      rw [List.getElem?_eq_getElem (by rw [pairToDyck_length]; omega),
        List.getElem?_eq_getElem (by rw [pairToDyck_length]; omega),
        pairToDyck_getElem_even m P1 V1 hi1 him, pairToDyck_getElem_even m P2 V2 hi1 him] at e0
      rw [List.getElem?_eq_getElem (by rw [pairToDyck_length]; omega),
        List.getElem?_eq_getElem (by rw [pairToDyck_length]; omega),
        pairToDyck_getElem_odd m P1 V1 hi1 him, pairToDyck_getElem_odd m P2 V2 hi1 him] at e1
      exact ⟨not_congr (by simpa using e0), by simpa using e1⟩
    ext x
    · constructor <;> intro hx
      · exact ((hget x (Finset.mem_Icc.mp (h1.1 hx)).1 (Finset.mem_Icc.mp (h1.1 hx)).2).2).mp hx
      · exact ((hget x (Finset.mem_Icc.mp (h2.1 hx)).1 (Finset.mem_Icc.mp (h2.1 hx)).2).2).mpr hx
    · constructor <;> intro hx
      · by_contra hnx
        exact (((hget x (Finset.mem_Icc.mp (h1.2.1 hx)).1 (Finset.mem_Icc.mp (h1.2.1 hx)).2).1).mpr hnx) hx
      · by_contra hnx
        exact (((hget x (Finset.mem_Icc.mp (h2.2.1 hx)).1 (Finset.mem_Icc.mp (h2.2.1 hx)).2).1).mp hnx) hx
  · intro w hw
    rw [mem_dyckWords] at hw
    rcases hw with ⟨hwlen, hwbal, hwpref⟩
    let P := (Finset.Icc 1 m).filter fun i => w.getD (2 * (i - 1) + 1) false = true
    let V := (Finset.Icc 1 m).filter fun i => w.getD (2 * (i - 1)) true = false
    have hw_eq : pairToDyck m (P, V) = w := by
      apply List.ext_getElem (by rw [pairToDyck_length, hwlen])
      intro idx hidx1 hidx2
      let i := idx / 2 + 1
      have hi1 : 1 ≤ i := by omega
      have him : i ≤ m := by omega
      by_cases hev : idx % 2 = 0
      · have hidx_eq : idx = 2 * (i - 1) := by omega
        rw [show (pairToDyck m (P, V))[idx]'hidx1 = (pairToDyck m (P, V))[2 * (i - 1)]'(by rw [pairToDyck_length]; omega) by congr 1]
        rw [pairToDyck_getElem_even m P V hi1 him]
        have hVmem : i ∈ V ↔ w[idx]'hidx2 = false := by
          simp [V, hi1, him, ← hidx_eq, List.getElem?_eq_getElem hidx2]
        cases hx : w[idx]'hidx2 <;> simp [hVmem, hx]
      · have hidx_eq : idx = 2 * (i - 1) + 1 := by omega
        rw [show (pairToDyck m (P, V))[idx]'hidx1 = (pairToDyck m (P, V))[2 * (i - 1) + 1]'(by rw [pairToDyck_length]; omega) by congr 1]
        rw [pairToDyck_getElem_odd m P V hi1 him]
        have hPmem : i ∈ P ↔ w[idx]'hidx2 = true := by
          simp [P, hi1, him, ← hidx_eq, List.getElem?_eq_getElem hidx2]
        cases hx : w[idx]'hidx2 <;> simp [hPmem, hx]
    have hPsub : P ⊆ Finset.Icc 1 m := Finset.filter_subset _ _
    have hVsub : V ⊆ Finset.Icc 1 m := Finset.filter_subset _ _
    have hcard : P.card = V.card := by
      have h1 := dyckBal_pairToDyck_prefix m P V hPsub hVsub m le_rfl
      have hPm : P.filter (· ≤ m) = P := Finset.filter_true_of_mem fun x hx => (Finset.mem_Icc.mp (hPsub hx)).2
      have hVm : V.filter (· ≤ m) = V := Finset.filter_true_of_mem fun x hx => (Finset.mem_Icc.mp (hVsub hx)).2
      have hbal0 : dyckBal (pairToDyck m (P, V)) = 0 := hw_eq ▸ hwbal
      simp only [pairToDyck] at hbal0
      rw [h1, hPm, hVm] at hbal0
      omega
    have hpref_ineq : ∀ k, 1 ≤ k → k ≤ m → (V.filter (· ≤ k)).card ≤ (P.filter (· < k)).card := by
      intro k hk1 hkm
      have hge0 : 0 ≤ dyckBal ((pairToDyck m (P, V)).take (2 * (k - 1) + 1)) := by
        rw [hw_eq]; exact hwpref _ (List.take_prefix _ w)
      rw [pairToDyck_take_odd m P V hk1 hkm, dyckBal_append,
        dyckBal_pairToDyck_prefix m P V hPsub hVsub (k - 1) (by omega)] at hge0
      have hPk : P.filter (· ≤ k - 1) = P.filter (· < k) := by
        ext x; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
      have hVsplit := card_filter_le_succ V (k - 1)
      rw [show k - 1 + 1 = k by omega] at hVsplit
      rw [hPk] at hge0
      by_cases hv : k ∈ V <;> simp [hv, dyckBal] at hge0 hVsplit ⊢ <;> omega
    refine ⟨(P, V), (mem_validPairs m P V).mpr ⟨hPsub, hVsub, hcard,
      (sort_zip_all_lt_iff hcard hPsub hVsub).mpr hpref_ineq⟩, hw_eq⟩

open ArcherCycle321

-- ============================================================
-- Part 1: k <= 2 cases
-- ============================================================

lemma containsDecreasing_one {word : List ℕ} (hne : word ≠ []) : containsDecreasing 1 word := by
  cases word with
  | nil => exact absurd rfl hne
  | cons x t => exact ⟨[x], List.Sublist.cons_cons x (List.nil_sublist t), rfl, by simp⟩

lemma avoiders_k_eq_one {n : ℕ} (hn : 1 ≤ n) : avoiders n 1 = ∅ := by
  ext p
  simp only [avoiders, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hperm, _, hndec, _⟩
  have hlen : p.length = n := by rw [hperm.length_eq, List.length_range']
  exact hndec (containsDecreasing_one (by intro h; simp [h] at hlen; omega))

lemma not_containsDecreasing_two_iff_pairwise {p : List ℕ} :
    ¬ containsDecreasing 2 p ↔ p.Pairwise (· ≤ ·) := by
  constructor
  · intro h
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    by_contra hlt
    have hgt : p[j] < p[i] := by omega
    apply h
    refine ⟨[p[i], p[j]], ?_, rfl, by simp [hgt]⟩
    have h1 : p = p.take i ++ p[i] :: p.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i p]
      congr 1
      exact List.drop_eq_getElem_cons hi
    have h2 : p.drop (i + 1) = (p.drop (i + 1)).take (j - i - 1) ++ p[j] :: p.drop (j + 1) := by
      have hlen_d : j - i - 1 < (p.drop (i + 1)).length := by simp; omega
      conv_lhs => rw [← List.take_append_drop (j - i - 1) (p.drop (i + 1))]
      congr 1
      rw [List.drop_eq_getElem_cons hlen_d]
      simp only [List.getElem_drop, List.drop_drop,
        show i + 1 + (j - i - 1) = j by omega,
        show i + 1 + (j - i - 1 + 1) = j + 1 by omega]
    conv_rhs => rw [h1, h2]
    apply List.sublist_append_of_sublist_right
    apply List.Sublist.cons_cons
    apply List.sublist_append_of_sublist_right
    exact List.Sublist.cons_cons _ (List.nil_sublist _)
  · intro hp ⟨entries, hsub, hlen, hdec⟩
    rcases List.length_eq_two.mp hlen with ⟨a, b, rfl⟩
    have hle : a ≤ b := by
      have := hp.sublist hsub
      simpa using this
    have hlt : b < a := by simpa using hdec
    omega

lemma perm_range'_eq_of_pairwise_le {n : ℕ} {p : List ℕ}
    (hperm : p.Perm (List.range' 1 n)) (hle : p.Pairwise (· ≤ ·)) :
    p = List.range' 1 n := by
  have h1 : (List.range' 1 n).Pairwise (· ≤ ·) := (List.pairwise_lt_range').imp le_of_lt
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hle h1

lemma avoiders_one_two : (avoiders 1 2).ncard = 1 := by
  have hset : avoiders 1 2 = {[1]} := by
    ext p
    simp only [avoiders, Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hperm, _, _, _⟩
      exact List.Perm.eq_singleton hperm
    · rintro rfl
      refine ⟨List.Perm.refl _, by simp [standardCycle], ?_, ?_⟩
      · rintro ⟨e, hsub, hlen, _⟩
        have := hsub.length_le; simp at this; omega
      · rintro ⟨e, hsub, hlen, _⟩
        have := hsub.length_le; simp [standardCycle] at this; omega
  rw [hset, Set.ncard_singleton]

lemma avoiders_ge_two_two {n : ℕ} (hn : 2 ≤ n) : avoiders n 2 = ∅ := by
  ext p
  simp only [avoiders, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hperm, hcyc, hndec, _⟩
  have hp : p = List.range' 1 n :=
    perm_range'_eq_of_pairwise_le hperm (not_containsDecreasing_two_iff_pairwise.mp hndec)
  subst hp
  have hiter : ∀ i : ℕ, (fun x : ℕ => (List.range' 1 n).getD (x - 1) 0)^[i] 1 = 1 := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih]
      rw [List.getD_eq_getElem _ _ (by simp; omega : 0 < (List.range' 1 n).length)]; simp
  have h2mem : 2 ∈ List.range' 1 n := by simp; omega
  have h2cyc : 2 ∈ standardCycle (List.range' 1 n) := hcyc.mem_iff.mpr h2mem
  simp only [standardCycle, List.mem_map, List.mem_range] at h2cyc
  rcases h2cyc with ⟨i, _, hi⟩
  rw [hiter i] at hi
  omega

-- ============================================================
-- Part 2: tailOf and 321-avoiding permutations of [1..m]
-- ============================================================

def tailOf (m : ℕ) (P V : Finset ℕ) : List ℕ :=
  let upper := V.sort
  let lower := (Finset.Icc 1 m \ V).sort
  (List.range' 1 m).map fun i =>
    let preceding := (P.filter fun j => j < i).card
    if i ∈ P then upper.getD preceding 0
    else lower.getD (i - 1 - preceding) 0

lemma edges_eq_tailOf (m : ℕ) (P V : Finset ℕ) :
    edges m P V = (0 :: tailOf m P V).zip (tailOf m P V ++ [0]) := rfl

lemma tailOf_length (m : ℕ) (P V : Finset ℕ) : (tailOf m P V).length = m := by
  simp [tailOf]

lemma tailOf_getElem (m : ℕ) (P V : Finset ℕ) {idx : ℕ} (hidx : idx < m) :
    (tailOf m P V)[idx]'(by rw [tailOf_length]; exact hidx) =
      let i := idx + 1
      let preceding := (P.filter fun j => j < i).card
      if i ∈ P then V.sort.getD preceding 0
      else (Finset.Icc 1 m \ V).sort.getD (i - 1 - preceding) 0 := by
  simp [tailOf, add_comm]

lemma card_filter_lt_lt_card {S : Finset ℕ} {i : ℕ} (hi : i ∈ S) :
    (S.filter (· < i)).card < S.card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have : i ∈ S.filter (· < i) := heq.symm ▸ hi
  simp at this

lemma card_filter_lt_strictMono {S : Finset ℕ} {i j : ℕ} (hi : i ∈ S) (hij : i < j) :
    (S.filter (· < i)).card < (S.filter (· < j)).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.monotone_filter_right S fun _ _ h => lt_trans h hij, ?_⟩
  intro heq
  have : i ∈ S.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
  rw [← heq] at this
  simp at this

lemma card_compl_lt_strictMono {m : ℕ} {P : Finset ℕ} (hP : P ⊆ Finset.Icc 1 m)
    {i j : ℕ} (hi1 : 1 ≤ i) (hi : i ∉ P) (hij : i < j) :
    i - 1 - (P.filter (· < i)).card < j - 1 - (P.filter (· < j)).card := by
  -- Notice (Icc 1 m  P).filter (· < k) has card k - 1 - (P.filter (· < k)).card for 1 ≤ k ≤ m + 1
  have hle_i : (P.filter (· < i)).card ≤ i - 1 := by
    have hsub : P.filter (· < i) ⊆ Finset.Icc 1 (i - 1) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have := Finset.mem_Icc.mp (hP hx.1)
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    have := Finset.card_le_card hsub
    simpa [Nat.card_Icc] using this
  have hdiff : (P.filter (· < j)).card - (P.filter (· < i)).card ≤ j - i - 1 := by
    have hsub : P.filter (· < j) \ P.filter (· < i) ⊆ Finset.Icc (i + 1) (j - 1) := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hx
      have hne : x ≠ i := fun h => hi (h ▸ hx.1.1)
      have hge : ¬ x < i := fun h => hx.2 ⟨hx.1.1, h⟩
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard_sdiff : (P.filter (· < j) \ P.filter (· < i)).card =
        (P.filter (· < j)).card - (P.filter (· < i)).card :=
      Finset.card_sdiff_of_subset (Finset.monotone_filter_right P fun _ _ h => lt_trans h hij)
    have hle := Finset.card_le_card hsub
    rw [hcard_sdiff] at hle
    simp only [Nat.card_Icc] at hle
    omega
  have hmono : (P.filter (· < i)).card ≤ (P.filter (· < j)).card :=
    Finset.card_le_card (Finset.monotone_filter_right P fun _ _ h => lt_trans h hij)
  omega

lemma card_compl_lt_bound {m : ℕ} {P : Finset ℕ} (hP : P ⊆ Finset.Icc 1 m)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) (hi : i ∉ P) :
    i - 1 - (P.filter (· < i)).card < m - P.card := by
  have hsub : P \ P.filter (· < i) ⊆ Finset.Icc (i + 1) m := by
    intro x hx
    rw [Finset.mem_sdiff, Finset.mem_filter] at hx
    have hne : x ≠ i := fun h => hi (h ▸ hx.1)
    have hge : ¬ x < i := fun h => hx.2 ⟨hx.1, h⟩
    have hxm := (Finset.mem_Icc.mp (hP hx.1)).2
    exact Finset.mem_Icc.mpr ⟨by omega, hxm⟩
  have hcs := Finset.card_sdiff_of_subset (Finset.filter_subset (· < i) P)
  have hle := Finset.card_le_card hsub
  rw [hcs] at hle
  simp only [Nat.card_Icc] at hle
  have hleP : P.card ≤ m := by
    have := Finset.card_le_card hP; simpa [Nat.card_Icc] using this
  have hle_i : (P.filter (· < i)).card ≤ P.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hle_i2 : (P.filter (· < i)).card ≤ i - 1 := by
    have hs : P.filter (· < i) ⊆ Finset.Icc 1 (i - 1) := by
      intro x hx; rw [Finset.mem_filter] at hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hP hx.1)).1, by omega⟩
    have := Finset.card_le_card hs; simpa [Nat.card_Icc] using this
  omega

lemma tailOf_perm {m : ℕ} {P V : Finset ℕ} (hpv : (P, V) ∈ validPairs m) :
    (tailOf m P V).Perm (List.range' 1 m) := by
  rw [mem_validPairs] at hpv
  rcases hpv with ⟨hP, hV, hcard, _⟩
  have hlenV : V.sort.length = V.card := Finset.length_sort (r := (· ≤ ·))
  have hlenL : (Finset.Icc 1 m \ V).sort.length = m - V.card := by
    rw [Finset.length_sort (r := (· ≤ ·)), Finset.card_sdiff_of_subset hV]
    simp [Nat.card_Icc]
  have hltV : V.sort.Pairwise (· < ·) := finset_sort_pairwise_lt V
  have hltL : (Finset.Icc 1 m \ V).sort.Pairwise (· < ·) := finset_sort_pairwise_lt _
  -- Show nodup and subset of range' 1 m, and same length!
  have hmem : ∀ x ∈ tailOf m P V, x ∈ List.range' 1 m := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨idx, hidx, rfl⟩
    rw [tailOf_length] at hidx
    rw [tailOf_getElem m P V hidx]
    dsimp only
    split_ifs with hmemP
    · have hlt : (P.filter (· < idx + 1)).card < V.sort.length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card hmemP
      rw [List.getD_eq_getElem _ _ hlt]
      have hxV : V.sort[(P.filter (· < idx + 1)).card]'hlt ∈ V :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
      have := Finset.mem_Icc.mp (hV hxV)
      rw [List.mem_range'_1]; omega
    · have hlt : idx + 1 - 1 - (P.filter (· < idx + 1)).card < (Finset.Icc 1 m \ V).sort.length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hP (by omega) (by omega) hmemP
      rw [List.getD_eq_getElem _ _ hlt]
      have hxL : (Finset.Icc 1 m \ V).sort[idx + 1 - 1 - (P.filter (· < idx + 1)).card]'hlt ∈ Finset.Icc 1 m \ V :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlt)
      have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hxL).1
      rw [List.mem_range'_1]; omega
  have hnodup : (tailOf m P V).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    rw [tailOf_length] at ha hb
    ext
    dsimp only at hab ⊢
    rw [tailOf_getElem m P V ha, tailOf_getElem m P V hb] at hab
    dsimp only at hab
    by_contra hne
    wlog hlt : a < b generalizing a b
    · exact this b (by rw [tailOf_length]; exact hb) hb a (by rw [tailOf_length]; exact ha) ha hab.symm (Ne.symm hne) (by omega)
    split_ifs at hab with haP hbP hbP
    · have ha' : (P.filter (· < a + 1)).card < V.sort.length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card haP
      have hb' : (P.filter (· < b + 1)).card < V.sort.length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card hbP
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hab
      have hidx_lt := card_filter_lt_strictMono haP (by omega : a + 1 < b + 1)
      exact ne_of_lt (List.pairwise_iff_getElem.mp hltV _ _ ha' hb' hidx_lt) hab
    · have ha' : (P.filter (· < a + 1)).card < V.sort.length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card haP
      have hb' : b + 1 - 1 - (P.filter (· < b + 1)).card < (Finset.Icc 1 m \ V).sort.length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hP (by omega) (by omega) hbP
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hab
      have h1 : V.sort[(P.filter (· < a + 1)).card]'ha' ∈ V :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha')
      have h2 : (Finset.Icc 1 m \ V).sort[b + 1 - 1 - (P.filter (· < b + 1)).card]'hb' ∉ V :=
        (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hb'))).2
      exact h2 (hab ▸ h1)
    · have ha' : a + 1 - 1 - (P.filter (· < a + 1)).card < (Finset.Icc 1 m \ V).sort.length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hP (by omega) (by omega) haP
      have hb' : (P.filter (· < b + 1)).card < V.sort.length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card hbP
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hab
      have h1 : (Finset.Icc 1 m \ V).sort[a + 1 - 1 - (P.filter (· < a + 1)).card]'ha' ∉ V :=
        (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ha'))).2
      have h2 : V.sort[(P.filter (· < b + 1)).card]'hb' ∈ V :=
        (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hb')
      exact h1 (hab.symm ▸ h2)
    · have ha' : a + 1 - 1 - (P.filter (· < a + 1)).card < (Finset.Icc 1 m \ V).sort.length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hP (by omega) (by omega) haP
      have hb' : b + 1 - 1 - (P.filter (· < b + 1)).card < (Finset.Icc 1 m \ V).sort.length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hP (by omega) (by omega) hbP
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb'] at hab
      have hidx_lt := card_compl_lt_strictMono hP (by omega) haP (by omega : a + 1 < b + 1)
      exact ne_of_lt (List.pairwise_iff_getElem.mp hltL _ _ ha' hb' hidx_lt) hab
  -- Nodup + subset + equal length => Perm!
  have htoFinset : (tailOf m P V).toFinset = (List.range' 1 m).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hmem x hx
    · rw [List.toFinset_card_of_nodup hnodup, List.toFinset_card_of_nodup (List.nodup_range'),
        tailOf_length, List.length_range']
  rw [List.perm_ext_iff_of_nodup hnodup (List.nodup_range')]
  intro x
  have := Finset.ext_iff.mp htoFinset x
  simpa only [List.mem_toFinset] using this

lemma tailOf_excedance_iff {m : ℕ} {P V : Finset ℕ} (hpv : (P, V) ∈ validPairs m)
    {i : ℕ} (hi1 : 1 ≤ i) (him : i ≤ m) :
    i < (tailOf m P V)[i - 1]'(by rw [tailOf_length]; omega) ↔ i ∈ P := by
  rw [mem_validPairs] at hpv
  rcases hpv with ⟨hP, hV, hcard, hall⟩
  have hpref := (sort_zip_all_lt_iff hcard hP hV).mp hall
  have hlenP : P.sort.length = P.card := Finset.length_sort (r := (· ≤ ·))
  have hlenV : V.sort.length = V.card := Finset.length_sort (r := (· ≤ ·))
  have hlenL : (Finset.Icc 1 m \ V).sort.length = m - V.card := by
    rw [Finset.length_sort (r := (· ≤ ·)), Finset.card_sdiff_of_subset hV]
    simp [Nat.card_Icc]
  have hltP : P.sort.Pairwise (· < ·) := finset_sort_pairwise_lt P
  have hltV : V.sort.Pairwise (· < ·) := finset_sort_pairwise_lt V
  have hltL : (Finset.Icc 1 m \ V).sort.Pairwise (· < ·) := finset_sort_pairwise_lt _
  rw [tailOf_getElem m P V (by omega)]
  have hi_eq : i - 1 + 1 = i := by omega
  simp only [hi_eq]
  by_cases hiP : i ∈ P
  · simp only [hiP, ↓reduceIte, iff_true]
    let r := (P.filter (· < i)).card
    have hr : r < P.card := card_filter_lt_lt_card hiP
    have hrV : r < V.sort.length := by rw [hlenV, ← hcard]; exact hr
    rw [List.getD_eq_getElem _ _ hrV]
    -- Show P.sort[r] = i
    have hPr : P.sort[r]'(by rw [hlenP]; exact hr) = i := by
      have hi_mem : i ∈ P.sort := (Finset.mem_sort (· ≤ ·)).mpr hiP
      rw [List.mem_iff_getElem] at hi_mem
      rcases hi_mem with ⟨j, hj, hji⟩
      have hr_eq_j : r = j := by
        have hsub : P.filter (· < i) = (Finset.range j).image (fun t => P.sort.getD t 0) := by
          ext x
          rw [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hxP, hxi⟩
            have hx_sort : x ∈ P.sort := (Finset.mem_sort (· ≤ ·)).mpr hxP
            rw [List.mem_iff_getElem] at hx_sort
            rcases hx_sort with ⟨t, ht, rfl⟩
            refine ⟨t, Finset.mem_range.mpr ?_, by rw [List.getD_eq_getElem _ _ ht]⟩
            by_contra hge
            have htj : j ≤ t := by omega
            rcases eq_or_lt_of_le htj with rfl | hlt
            · omega
            · have := List.pairwise_iff_getElem.mp hltP j t hj ht hlt; omega
          · rintro ⟨t, ht, rfl⟩
            rw [Finset.mem_range] at ht
            have ht' : t < P.sort.length := by omega
            rw [List.getD_eq_getElem _ _ ht']
            refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ht'), ?_⟩
            rw [← hji]
            exact List.pairwise_iff_getElem.mp hltP t j ht' hj ht
        have hinj : Set.InjOn (fun t => P.sort.getD t 0) (Finset.range j) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (List.pairwise_iff_getElem.mp hltP a b (by omega) (by omega) hlt) hab
          · exact ne_of_gt (List.pairwise_iff_getElem.mp hltP b a (by omega) (by omega) hgt) hab
        show (P.filter (· < i)).card = j
        rw [hsub, Finset.card_image_of_injOn hinj, Finset.card_range]
      subst hr_eq_j
      exact hji
    -- And P.sort[r] < V.sort[r] from hall!
    have hmem_zip : (P.sort[r]'(by rw [hlenP]; exact hr), V.sort[r]'hrV) ∈ P.sort.zip V.sort := by
      rw [List.mem_iff_getElem]
      exact ⟨r, by rw [List.length_zip, hlenP, hlenV, hcard, min_self]; omega, by simp⟩
    have hlt := of_decide_eq_true (List.all_eq_true.mp hall _ hmem_zip)
    rw [hPr] at hlt
    exact hlt
  · simp only [hiP, ↓reduceIte, iff_false, not_lt]
    let q := i - 1 - (P.filter (· < i)).card
    have hq : q < (Finset.Icc 1 m \ V).sort.length := by
      rw [hlenL, ← hcard]; exact card_compl_lt_bound hP hi1 him hiP
    rw [List.getD_eq_getElem _ _ hq]
    -- Show L.sort[q] ≤ i: there are i - (V.filter (· ≤ i)).card ≥ i - (P.filter (· < i)).card = q + 1 elements of L that are ≤ i!
    let L := Finset.Icc 1 m \ V
    have hL_le : q + 1 ≤ (L.filter (· ≤ i)).card := by
      have hdisj : Disjoint (L.filter (· ≤ i)) (V.filter (· ≤ i)) := by
        rw [Finset.disjoint_left]
        intro x hxL hxV
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxL).1).2 (Finset.mem_filter.mp hxV).1
      have hunion : L.filter (· ≤ i) ∪ V.filter (· ≤ i) = Finset.Icc 1 i := by
        ext x
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, L]
        constructor
        · rintro (⟨⟨⟨h1, _⟩, _⟩, hle⟩ | ⟨hxV, hle⟩)
          · exact ⟨h1, hle⟩
          · exact ⟨(Finset.mem_Icc.mp (hV hxV)).1, hle⟩
        · rintro ⟨h1, hle⟩
          by_cases hxV : x ∈ V
          · exact Or.inr ⟨hxV, hle⟩
          · exact Or.inl ⟨⟨⟨h1, by omega⟩, hxV⟩, hle⟩
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Nat.card_Icc] at hsum
      have hVi := hpref i hi1 him
      have hPi_le : (P.filter (· < i)).card ≤ i - 1 := by
        have hs : P.filter (· < i) ⊆ Finset.Icc 1 (i - 1) := by
          intro x hx; rw [Finset.mem_filter] at hx
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hP hx.1)).1, by omega⟩
        have := Finset.card_le_card hs; simpa [Nat.card_Icc] using this
      omega
    by_contra hgt
    push Not at hgt
    change i < (L.sort (· ≤ ·))[q]'hq at hgt
    change (L.sort (· ≤ ·)).Pairwise (· < ·) at hltL
    have hsub : L.filter (· ≤ i) ⊆ (Finset.range q).image (fun t => L.sort.getD t 0) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx_sort : x ∈ L.sort := (Finset.mem_sort (· ≤ ·)).mpr hx.1
      rw [List.mem_iff_getElem] at hx_sort
      rcases hx_sort with ⟨t, ht, rfl⟩
      rw [Finset.mem_image]
      refine ⟨t, Finset.mem_range.mpr ?_, by rw [List.getD_eq_getElem _ _ ht]⟩
      by_contra hge
      have hqt : q ≤ t := by omega
      rcases eq_or_lt_of_le hqt with rfl | hlt
      · omega
      · have := List.pairwise_iff_getElem.mp hltL q t hq ht hlt; omega
    have hle1 := Finset.card_le_card hsub
    have hle2 := Finset.card_image_le (f := fun t => L.sort.getD t 0) (s := Finset.range q)
    simp only [Finset.card_range] at hle2
    omega

lemma tailOf_not_containsDecreasing_three {m : ℕ} {P V : Finset ℕ} (hpv : (P, V) ∈ validPairs m) :
    ¬ containsDecreasing 3 (tailOf m P V) := by
  rw [mem_validPairs] at hpv
  rcases hpv with ⟨hP, hV, hcard, _⟩
  have hlenV : V.sort.length = V.card := Finset.length_sort (r := (· ≤ ·))
  have hlenL : (Finset.Icc 1 m \ V).sort.length = m - V.card := by
    rw [Finset.length_sort (r := (· ≤ ·)), Finset.card_sdiff_of_subset hV]
    simp [Nat.card_Icc]
  have hltV : V.sort.Pairwise (· < ·) := finset_sort_pairwise_lt V
  have hltL : (Finset.Icc 1 m \ V).sort.Pairwise (· < ·) := finset_sort_pairwise_lt _
  -- Helper: if i < j and (i+1 ∈ P ↔ j+1 ∈ P), then tail[i] < tail[j]
  have hinc : ∀ a b (ha : a < m) (hb : b < m), a < b →
      ((a + 1 ∈ P) ↔ (b + 1 ∈ P)) →
      (tailOf m P V)[a]'(by rw [tailOf_length]; exact ha) <
      (tailOf m P V)[b]'(by rw [tailOf_length]; exact hb) := by
    intro a b ha hb hab hiff
    rw [tailOf_getElem m P V ha, tailOf_getElem m P V hb]
    dsimp only
    by_cases haP : a + 1 ∈ P
    · have hbP : b + 1 ∈ P := hiff.mp haP
      simp only [haP, hbP, ↓reduceIte]
      have ha' : (P.filter (· < a + 1)).card < V.sort.length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card haP
      have hb' : (P.filter (· < b + 1)).card < V.sort.length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card hbP
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb']
      exact List.pairwise_iff_getElem.mp hltV _ _ ha' hb' (card_filter_lt_strictMono haP (by omega))
    · have hbP : b + 1 ∉ P := fun h => haP (hiff.mpr h)
      simp only [haP, hbP, ↓reduceIte]
      have ha' : a + 1 - 1 - (P.filter (· < a + 1)).card < (Finset.Icc 1 m \ V).sort.length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hP (by omega) (by omega) haP
      have hb' : b + 1 - 1 - (P.filter (· < b + 1)).card < (Finset.Icc 1 m \ V).sort.length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hP (by omega) (by omega) hbP
      rw [List.getD_eq_getElem _ _ ha', List.getD_eq_getElem _ _ hb']
      exact List.pairwise_iff_getElem.mp hltL _ _ ha' hb' (card_compl_lt_strictMono hP (by omega) haP (by omega))
  -- From a 3-element decreasing sublist, extract indices i < j < k with tail[i] > tail[j] > tail[k]
  rintro ⟨e, hsub, hlen, hdec⟩
  rcases List.length_eq_three.mp hlen with ⟨x, y, z, rfl⟩
  have hdec' : (y < x ∧ z < x) ∧ z < y := by simpa using hdec
  have hxy : y < x := hdec'.1.1
  have hyz : z < y := hdec'.2
  have hxz : z < x := hdec'.1.2
  -- Extract indices a < b < c in tailOf m P V
  have hidx : ∃ a b c, ∃ (ha : a < (tailOf m P V).length) (hb : b < (tailOf m P V).length)
      (hc : c < (tailOf m P V).length),
      a < b ∧ b < c ∧ (tailOf m P V)[a]'ha = x ∧ (tailOf m P V)[b]'hb = y ∧ (tailOf m P V)[c]'hc = z := by
    have hex : ∀ (l : List ℕ) (x y z : ℕ), List.Sublist [x, y, z] l →
        ∃ a b c, ∃ (ha : a < l.length) (hb : b < l.length) (hc : c < l.length),
          a < b ∧ b < c ∧ l[a]'ha = x ∧ l[b]'hb = y ∧ l[c]'hc = z := by
      intro l
      induction l with
      | nil => intro x y z h; cases h
      | cons h t ih =>
        intro x y z hsub
        cases hsub with
        | cons _ hsub' =>
          rcases ih x y z hsub' with ⟨a, b, c, ha, hb, hc, hab, hbc, hx, hy, hz⟩
          exact ⟨a + 1, b + 1, c + 1, by simp; omega, by simp; omega, by simp; omega,
            by omega, by omega, hx, hy, hz⟩
        | cons_cons _ hsub' =>
          -- [y, z] <+ t
          have hex2 : ∀ (l' : List ℕ) (y z : ℕ), List.Sublist [y, z] l' →
              ∃ b c, ∃ (hb : b < l'.length) (hc : c < l'.length), b < c ∧ l'[b]'hb = y ∧ l'[c]'hc = z := by
            intro l'
            induction l' with
            | nil => intro y z h; cases h
            | cons h' t' ih' =>
              intro y z hs
              cases hs with
              | cons _ hs' =>
                rcases ih' y z hs' with ⟨b, c, hb, hc, hbc, hy, hz⟩
                exact ⟨b + 1, c + 1, by simp; omega, by simp; omega, by omega, hy, hz⟩
              | cons_cons _ hs' =>
                have hz_mem : z ∈ t' := List.Sublist.subset hs' (by simp)
                rw [List.mem_iff_getElem] at hz_mem
                rcases hz_mem with ⟨c, hc, hcz⟩
                exact ⟨0, c + 1, by simp, by simp; omega, by omega, rfl, hcz⟩
          rcases hex2 t y z hsub' with ⟨b, c, hb, hc, hbc, hy, hz⟩
          exact ⟨0, b + 1, c + 1, by simp, by simp; omega, by simp; omega, by omega, by omega, rfl, hy, hz⟩
    exact hex _ x y z hsub
  rcases hidx with ⟨a, b, c, ha, hb, hc, hab, hbc, hxa, hyb, hzc⟩
  rw [tailOf_length] at ha hb hc
  -- Pigeonhole on membership in P among {a+1, b+1, c+1}
  by_cases haP : a + 1 ∈ P
  · by_cases hbP : b + 1 ∈ P
    · have hlt := hinc a b ha hb hab (iff_of_true haP hbP); rw [hxa, hyb] at hlt; omega
    · by_cases hcP : c + 1 ∈ P
      · have hlt := hinc a c ha hc (lt_trans hab hbc) (iff_of_true haP hcP); rw [hxa, hzc] at hlt; omega
      · have hlt := hinc b c hb hc hbc (iff_of_false hbP hcP); rw [hyb, hzc] at hlt; omega
  · by_cases hbP : b + 1 ∈ P
    · by_cases hcP : c + 1 ∈ P
      · have hlt := hinc b c hb hc hbc (iff_of_true hbP hcP); rw [hyb, hzc] at hlt; omega
      · have hlt := hinc a c ha hc (lt_trans hab hbc) (iff_of_false haP hcP); rw [hxa, hzc] at hlt; omega
    · have hlt := hinc a b ha hb hab (iff_of_false haP hbP); rw [hxa, hyb] at hlt; omega

open ArcherCycle321

-- ============================================================
-- Part 3: Surjectivity of tailOf onto 321-avoiding perms of [1..m]
-- ============================================================

lemma sublist_three_of_indices {l : List ℕ} {a b c : ℕ}
    (ha : a < l.length) (hb : b < l.length) (hc : c < l.length)
    (hab : a < b) (hbc : b < c) :
    List.Sublist [l[a]'ha, l[b]'hb, l[c]'hc] l := by
  have h1 : l = l.take a ++ l[a]'ha :: l.drop (a + 1) := by
    conv_lhs => rw [← List.take_append_drop a l]
    congr 1; exact List.drop_eq_getElem_cons ha
  have hb' : b - a - 1 < (l.drop (a + 1)).length := by simp; omega
  have h2 : l.drop (a + 1) = (l.drop (a + 1)).take (b - a - 1) ++ l[b]'hb :: l.drop (b + 1) := by
    conv_lhs => rw [← List.take_append_drop (b - a - 1) (l.drop (a + 1))]
    congr 1
    rw [List.drop_eq_getElem_cons hb']
    simp only [List.getElem_drop, List.drop_drop, show a + 1 + (b - a - 1) = b by omega,
      show a + 1 + (b - a - 1 + 1) = b + 1 by omega]
  have hc' : c - b - 1 < (l.drop (b + 1)).length := by simp; omega
  have h3 : l.drop (b + 1) = (l.drop (b + 1)).take (c - b - 1) ++ l[c]'hc :: l.drop (c + 1) := by
    conv_lhs => rw [← List.take_append_drop (c - b - 1) (l.drop (b + 1))]
    congr 1
    rw [List.drop_eq_getElem_cons hc']
    simp only [List.getElem_drop, List.drop_drop, show b + 1 + (c - b - 1) = c by omega,
      show b + 1 + (c - b - 1 + 1) = c + 1 by omega]
  rw [h3] at h2; rw [h2] at h1
  conv_rhs => rw [h1]
  apply List.sublist_append_of_sublist_right
  apply List.Sublist.cons_cons
  apply List.sublist_append_of_sublist_right
  apply List.Sublist.cons_cons
  apply List.sublist_append_of_sublist_right
  exact List.Sublist.cons_cons _ (List.nil_sublist _)

lemma tail_eq_tailOf_of_avoid_321 {m : ℕ} {tail : List ℕ}
    (hperm : tail.Perm (List.range' 1 m)) (h321 : ¬ containsDecreasing 3 tail) :
    let P := (Finset.Icc 1 m).filter fun i => i < tail.getD (i - 1) 0
    let V := P.image fun i => tail.getD (i - 1) 0
    (P, V) ∈ validPairs m ∧ tail = tailOf m P V := by
  intro P V
  have hlen : tail.length = m := by rw [hperm.length_eq, List.length_range']
  have hnodup : tail.Nodup := hperm.nodup_iff.mpr (List.nodup_range')
  have hmem_icc : ∀ x, x ∈ tail ↔ 1 ≤ x ∧ x ≤ m := by
    intro x; rw [hperm.mem_iff]; simp; omega
  have hPsub : P ⊆ Finset.Icc 1 m := Finset.filter_subset _ _
  have hVsub : V ⊆ Finset.Icc 1 m := by
    intro y hy
    rw [Finset.mem_image] at hy
    rcases hy with ⟨i, hiP, rfl⟩
    have hi := Finset.mem_Icc.mp (hPsub hiP)
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact Finset.mem_Icc.mpr ((hmem_icc _).mp (List.getElem_mem _))
  have hinj_tail : Set.InjOn (fun i => tail.getD (i - 1) 0) (Finset.Icc 1 m) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb
    dsimp only at hab
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
    have : a - 1 = b - 1 := (List.Nodup.getElem_inj_iff hnodup).mp hab
    omega
  have hcard : P.card = V.card := (Finset.card_image_of_injOn (hinj_tail.mono (by exact_mod_cast hPsub))).symm
  -- Step 1: tail is strictly increasing on P
  have hincP : ∀ i j (hiP : i ∈ P) (hjP : j ∈ P), i < j →
      tail[i - 1]'(by have := Finset.mem_Icc.mp (hPsub hiP); omega) <
      tail[j - 1]'(by have := Finset.mem_Icc.mp (hPsub hjP); omega) := by
    intro i j hiP hjP hij
    have hi := Finset.mem_Icc.mp (hPsub hiP)
    have hj := Finset.mem_Icc.mp (hPsub hjP)
    have hti : i < tail[i - 1]'(by omega) := by
      have := (Finset.mem_filter.mp hiP).2; rwa [List.getD_eq_getElem _ _ (by omega)] at this
    have htj : j < tail[j - 1]'(by omega) := by
      have := (Finset.mem_filter.mp hjP).2; rwa [List.getD_eq_getElem _ _ (by omega)] at this
    by_contra hge
    have hne : tail[i - 1]'(by omega) ≠ tail[j - 1]'(by omega) := by
      intro h; have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
    have hgt : tail[j - 1]'(by omega) < tail[i - 1]'(by omega) := by omega
    -- There must exist k > j with tail[k - 1] ≤ j!
    have hex_k : ∃ k, ∃ (_ : j < k) (_ : k ≤ m), tail[k - 1]'(by omega) ≤ j := by
      by_contra hall
      push Not at hall
      -- Every element of Icc 1 j must appear in (Finset.Icc 1 j).image (fun r => tail.getD (r - 1) 0),
      -- yet tail[j - 1] > j is in that image, contradiction on cardinality!
      have hsub : Finset.Icc 1 j ⊆ (Finset.Icc 1 j).image (fun r => tail.getD (r - 1) 0) \ {tail[j - 1]'(by omega)} := by
        intro x hx
        have hxm := Finset.mem_Icc.mp hx
        have hx_tail : x ∈ tail := (hmem_icc x).mpr ⟨hxm.1, by omega⟩
        rw [List.mem_iff_getElem] at hx_tail
        rcases hx_tail with ⟨idx, hidx, rfl⟩
        rw [Finset.mem_sdiff, Finset.mem_image, Finset.mem_singleton]
        refine ⟨⟨idx + 1, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩, ?_⟩
        · by_contra hgtj
          have := hall (idx + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at this
          omega
        · simp only [Nat.add_sub_cancel]; rw [List.getD_eq_getElem _ _ hidx]
        · intro heq; omega
      have hle := Finset.card_le_card hsub
      have hmem_img : tail[j - 1]'(by omega) ∈ (Finset.Icc 1 j).image (fun r => tail.getD (r - 1) 0) :=
        Finset.mem_image.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj.1, le_rfl⟩, by rw [List.getD_eq_getElem _ _ (by omega)]⟩
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hmem_img), Finset.card_singleton,
        Finset.card_image_of_injOn (hinj_tail.mono (by
          intro x hx; simp only [Finset.mem_coe, Finset.mem_Icc] at hx ⊢; exact ⟨hx.1, by omega⟩))] at hle
      simp only [Nat.card_Icc] at hle
      omega
    rcases hex_k with ⟨k, hjk, hkm, htk⟩
    apply h321
    refine ⟨[tail[i - 1]'(by omega), tail[j - 1]'(by omega), tail[k - 1]'(by omega)],
      sublist_three_of_indices (by omega) (by omega) (by omega) (by omega) (by omega), rfl, ?_⟩
    simp; omega
  -- Step 2: tail is strictly increasing on Icc 1 m  P
  have hincC : ∀ i j (hiC : i ∈ Finset.Icc 1 m \ P) (hjC : j ∈ Finset.Icc 1 m \ P), i < j →
      tail[i - 1]'(by have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hiC).1; omega) <
      tail[j - 1]'(by have := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hjC).1; omega) := by
    intro i j hiC hjC hij
    have hi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hiC).1
    have hj := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hjC).1
    have hti : tail[i - 1]'(by omega) ≤ i := by
      have hni := (Finset.mem_sdiff.mp hiC).2
      simp only [P, Finset.mem_filter, Finset.mem_Icc, hi.1, hi.2, true_and, and_true, not_lt] at hni
      rwa [List.getD_eq_getElem _ _ (by omega)] at hni
    by_contra hge
    have hne : tail[i - 1]'(by omega) ≠ tail[j - 1]'(by omega) := by
      intro h; have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega
    have hgt : tail[j - 1]'(by omega) < tail[i - 1]'(by omega) := by omega
    -- There must exist h < i with tail[h - 1] > i!
    have hex_h : ∃ h, ∃ (_ : 1 ≤ h) (_ : h < i), i < tail[h - 1]'(by omega) := by
      by_contra hall
      push Not at hall
      -- Every r ∈ Icc 1 i has tail[r-1] ≤ i, and tail[j-1] ≤ i is NOT in that image!
      have hsub : (Finset.Icc 1 i).image (fun r => tail.getD (r - 1) 0) ⊆
          Finset.Icc 1 i \ {tail[j - 1]'(by omega)} := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨r, hr, rfl⟩
        have hrm := Finset.mem_Icc.mp hr
        rw [List.getD_eq_getElem _ _ (by omega), Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_singleton]
        refine ⟨⟨((hmem_icc _).mp (List.getElem_mem _)).1, ?_⟩, ?_⟩
        · rcases eq_or_lt_of_le hrm.2 with rfl | hlt
          · exact hti
          · exact hall r hrm.1 hlt
        · intro heq
          have := (List.Nodup.getElem_inj_iff hnodup).mp heq; omega
      have hle := Finset.card_le_card hsub
      have htj_mem : tail[j - 1]'(by omega) ∈ Finset.Icc 1 i :=
        Finset.mem_Icc.mpr ⟨((hmem_icc _).mp (List.getElem_mem _)).1, by omega⟩
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr htj_mem), Finset.card_singleton,
        Finset.card_image_of_injOn (hinj_tail.mono (by
          intro x hx; simp only [Finset.mem_coe, Finset.mem_Icc] at hx ⊢; exact ⟨hx.1, by omega⟩))] at hle
      simp only [Nat.card_Icc] at hle
      omega
    rcases hex_h with ⟨h, hh1, hhi, hth⟩
    apply h321
    refine ⟨[tail[h - 1]'(by omega), tail[i - 1]'(by omega), tail[j - 1]'(by omega)],
      sublist_three_of_indices (by omega) (by omega) (by omega) (by omega) (by omega), rfl, ?_⟩
    simp; omega
  -- Step 3: V.sort = P.sort.map (fun i => tail.getD (i - 1) 0)
  have hVsort : V.sort (· ≤ ·) = (P.sort (· ≤ ·)).map (fun i => tail.getD (i - 1) 0) := by
    have hpermV : ((P.sort (· ≤ ·)).map (fun i => tail.getD (i - 1) 0)).Perm (V.sort (· ≤ ·)) := by
      have hnd1 : ((P.sort (· ≤ ·)).map (fun i => tail.getD (i - 1) 0)).Nodup := by
        rw [List.nodup_map_iff_inj_on (Finset.sort_nodup P (· ≤ ·))]
        intro a ha b hb hab
        exact hinj_tail (hPsub ((Finset.mem_sort (· ≤ ·)).mp ha))
          (hPsub ((Finset.mem_sort (· ≤ ·)).mp hb)) hab
      rw [List.perm_ext_iff_of_nodup hnd1 (Finset.sort_nodup V (· ≤ ·))]
      intro y
      simp only [List.mem_map, Finset.mem_sort, V, Finset.mem_image]
    have hsorted1 : ((P.sort (· ≤ ·)).map (fun i => tail.getD (i - 1) 0)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      apply (finset_sort_pairwise_lt P).imp_of_mem
      intro a b ha hb hab
      have haP : a ∈ P := (Finset.mem_sort (· ≤ ·)).mp ha
      have hbP : b ∈ P := (Finset.mem_sort (· ≤ ·)).mp hb
      have haI := Finset.mem_Icc.mp (hPsub haP)
      have hbI := Finset.mem_Icc.mp (hPsub hbP)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact le_of_lt (hincP a b haP hbP hab)
    exact (hpermV.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted1
      (Finset.pairwise_sort V (· ≤ ·))).symm
  -- Step 4: (Icc 1 m  V).sort = (Icc 1 m  P).sort.map (fun i => tail.getD (i - 1) 0)
  have hLsort : (Finset.Icc 1 m \ V).sort (· ≤ ·) =
      ((Finset.Icc 1 m \ P).sort (· ≤ ·)).map (fun i => tail.getD (i - 1) 0) := by
    let C := Finset.Icc 1 m \ P
    have hCsub : C ⊆ Finset.Icc 1 m := Finset.sdiff_subset
    have hpermL : ((C.sort (· ≤ ·)).map (fun i => tail.getD (i - 1) 0)).Perm ((Finset.Icc 1 m \ V).sort (· ≤ ·)) := by
      have hnd1 : ((C.sort (· ≤ ·)).map (fun i => tail.getD (i - 1) 0)).Nodup := by
        rw [List.nodup_map_iff_inj_on (Finset.sort_nodup C (· ≤ ·))]
        intro a ha b hb hab
        exact hinj_tail (hCsub ((Finset.mem_sort (· ≤ ·)).mp ha))
          (hCsub ((Finset.mem_sort (· ≤ ·)).mp hb)) hab
      rw [List.perm_ext_iff_of_nodup hnd1 (Finset.sort_nodup _ (· ≤ ·))]
      intro y
      simp only [List.mem_map, Finset.mem_sort, Finset.mem_sdiff, C, V, Finset.mem_image]
      constructor
      · rintro ⟨i, ⟨hiI, hiP⟩, rfl⟩
        have hi := Finset.mem_Icc.mp hiI
        refine ⟨?_, ?_⟩
        · rw [List.getD_eq_getElem _ _ (by omega)]
          exact Finset.mem_Icc.mpr ((hmem_icc _).mp (List.getElem_mem _))
        · rintro ⟨j, hjP, hjy⟩
          have heq := hinj_tail (hPsub hjP) hiI hjy
          exact hiP (heq ▸ hjP)
      · rintro ⟨hyI, hyV⟩
        have hy_tail : y ∈ tail := (hmem_icc y).mpr (Finset.mem_Icc.mp hyI)
        rw [List.mem_iff_getElem] at hy_tail
        rcases hy_tail with ⟨idx, hidx, rfl⟩
        refine ⟨idx + 1, ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
        · intro hPmem
          exact hyV ⟨idx + 1, hPmem, by simp only [Nat.add_sub_cancel]; rw [List.getD_eq_getElem _ _ hidx]⟩
        · simp only [Nat.add_sub_cancel]; rw [List.getD_eq_getElem _ _ hidx]
    have hsorted1 : ((C.sort (· ≤ ·)).map (fun i => tail.getD (i - 1) 0)).Pairwise (· ≤ ·) := by
      rw [List.pairwise_map]
      apply (finset_sort_pairwise_lt C).imp_of_mem
      intro a b ha hb hab
      have haC : a ∈ C := (Finset.mem_sort (· ≤ ·)).mp ha
      have hbC : b ∈ C := (Finset.mem_sort (· ≤ ·)).mp hb
      have haI := Finset.mem_Icc.mp (hCsub haC)
      have hbI := Finset.mem_Icc.mp (hCsub hbC)
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      exact le_of_lt (hincC a b haC hbC hab)
    exact (hpermL.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2) hsorted1
      (Finset.pairwise_sort _ (· ≤ ·))).symm
  -- Step 5: (P, V) ∈ validPairs m
  have hpv : (P, V) ∈ validPairs m := by
    rw [mem_validPairs]
    refine ⟨hPsub, hVsub, hcard, ?_⟩
    rw [List.all_eq_true]
    intro pair hpair
    rw [hVsort, List.mem_iff_getElem] at hpair
    rcases hpair with ⟨r, hr, rfl⟩
    simp only [List.length_zip, List.length_map, min_self] at hr
    simp only [List.getElem_zip, List.getElem_map, decide_eq_true_eq]
    have hiP : (P.sort (· ≤ ·))[r]'hr ∈ P := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr)
    exact (Finset.mem_filter.mp hiP).2
  -- Step 6: tail = tailOf m P V
  have htail_eq : tail = tailOf m P V := by
    apply List.ext_getElem (by rw [hlen, tailOf_length])
    intro idx h1 h2
    rw [hlen] at h1
    rw [tailOf_getElem m P V h1]
    dsimp only
    let i := idx + 1
    -- Helper: for any S ⊆ Icc 1 m and x ∈ S, S.sort[(S.filter (· < x)).card] = x
    have hsort_idx : ∀ (S : Finset ℕ) (x : ℕ) (hx : x ∈ S),
        (S.sort (· ≤ ·))[(S.filter (· < x)).card]'(by
          rw [Finset.length_sort]; exact card_filter_lt_lt_card hx) = x := by
      intro S x hx
      have hx_mem : x ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hx
      rw [List.mem_iff_getElem] at hx_mem
      rcases hx_mem with ⟨j, hj, hxj⟩
      have hltS := finset_sort_pairwise_lt S
      have hcard_j : (S.filter (· < x)).card = j := by
        have hsub : S.filter (· < x) = (Finset.range j).image (fun t => (S.sort (· ≤ ·)).getD t 0) := by
          ext y
          rw [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨hyS, hyx⟩
            have hy_mem : y ∈ S.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hyS
            rw [List.mem_iff_getElem] at hy_mem
            rcases hy_mem with ⟨t, ht, rfl⟩
            refine ⟨t, Finset.mem_range.mpr ?_, by rw [List.getD_eq_getElem _ _ ht]⟩
            by_contra hge
            rcases eq_or_lt_of_le (show j ≤ t by omega) with rfl | hlt
            · omega
            · have := List.pairwise_iff_getElem.mp hltS j t hj ht hlt; omega
          · rintro ⟨t, ht, rfl⟩
            rw [Finset.mem_range] at ht
            have ht' : t < (S.sort (· ≤ ·)).length := by omega
            rw [List.getD_eq_getElem _ _ ht']
            refine ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ht'), ?_⟩
            rw [← hxj]
            exact List.pairwise_iff_getElem.mp hltS t j ht' hj ht
        have hinj : Set.InjOn (fun t => (S.sort (· ≤ ·)).getD t 0) (Finset.range j) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (List.pairwise_iff_getElem.mp hltS a b (by omega) (by omega) hlt) hab
          · exact ne_of_gt (List.pairwise_iff_getElem.mp hltS b a (by omega) (by omega) hgt) hab
        rw [hsub, Finset.card_image_of_injOn hinj, Finset.card_range]
      simp only [hcard_j]
      exact hxj
    split_ifs with hiP
    · have hr : (P.filter (· < i)).card < (V.sort (· ≤ ·)).length := by
        rw [Finset.length_sort, ← hcard]; exact card_filter_lt_lt_card hiP
      rw [List.getD_eq_getElem _ _ hr]
      have h1' : (V.sort (· ≤ ·))[(P.filter (· < i)).card]'hr =
          tail.getD ((P.sort (· ≤ ·))[(P.filter (· < i)).card]'(by
            rw [Finset.length_sort]; exact card_filter_lt_lt_card hiP) - 1) 0 := by
        simp only [hVsort, List.getElem_map]
      rw [h1', hsort_idx P i hiP, List.getD_eq_getElem _ _ (by omega)]
      simp [i]
    · let C := Finset.Icc 1 m \ P
      have hiC : i ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hiP⟩
      have hCcard : (C.filter (· < i)).card = i - 1 - (P.filter (· < i)).card := by
        have hdisj : Disjoint (C.filter (· < i)) (P.filter (· < i)) := by
          rw [Finset.disjoint_left]
          intro x hxC hxP
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hxC).1).2 (Finset.mem_filter.mp hxP).1
        have hunion : C.filter (· < i) ∪ P.filter (· < i) = Finset.Icc 1 (i - 1) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Icc, C]
          constructor
          · rintro (⟨⟨⟨h1, _⟩, _⟩, hlt⟩ | ⟨hxP, hlt⟩)
            · exact ⟨h1, by omega⟩
            · exact ⟨(Finset.mem_Icc.mp (hPsub hxP)).1, by omega⟩
          · rintro ⟨h1, hle⟩
            by_cases hxP : x ∈ P
            · exact Or.inr ⟨hxP, by omega⟩
            · exact Or.inl ⟨⟨⟨h1, by omega⟩, hxP⟩, by omega⟩
        have hsum := Finset.card_union_of_disjoint hdisj
        rw [hunion, Nat.card_Icc] at hsum
        omega
      have hq : i - 1 - (P.filter (· < i)).card < ((Finset.Icc 1 m \ V).sort (· ≤ ·)).length := by
        rw [Finset.length_sort, Finset.card_sdiff_of_subset hVsub, ← hcard]
        have hm1 : (Finset.Icc 1 m).card = m := by simp [Nat.card_Icc]
        rw [hm1]
        exact card_compl_lt_bound hPsub (by omega) (by omega) hiP
      rw [List.getD_eq_getElem _ _ hq]
      have h1' : ((Finset.Icc 1 m \ V).sort (· ≤ ·))[i - 1 - (P.filter (· < i)).card]'hq =
          tail.getD ((C.sort (· ≤ ·))[i - 1 - (P.filter (· < i)).card]'(by
            rw [Finset.length_sort (r := (· ≤ ·)), ← hCcard]; exact card_filter_lt_lt_card hiC) - 1) 0 := by
        simp only [hLsort, C, List.getElem_map]
      rw [h1']
      have h2' : (C.sort (· ≤ ·))[i - 1 - (P.filter (· < i)).card]'(by
          rw [Finset.length_sort (r := (· ≤ ·)), ← hCcard]; exact card_filter_lt_lt_card hiC) = i := by
        have := hsort_idx C i hiC
        simpa only [hCcard] using this
      rw [h2', List.getD_eq_getElem _ _ (by omega)]
      simp [i]
  exact ⟨hpv, htail_eq⟩

-- ============================================================
-- Part 4: Cycle bijection (tail <-> single cycle p)
-- ============================================================

def cycleOf (m : ℕ) (tail : List ℕ) : List ℕ :=
  let arrows := (0 :: tail).zip (tail ++ [0])
  (List.range (m + 1)).map fun i =>
    match arrows.find? (fun a => decide (a.1 = i)) with
    | some a => a.2 + 1
    | none => 0

lemma cycleOf_length (m : ℕ) (tail : List ℕ) : (cycleOf m tail).length = m + 1 := by
  simp [cycleOf]

lemma cycleOf_getD_edge {m : ℕ} {tail : List ℕ} (hperm : tail.Perm (List.range' 1 m))
    {a b : ℕ} (hab : (a, b) ∈ (0 :: tail).zip (tail ++ [0])) :
    (cycleOf m tail).getD a 0 = b + 1 := by
  have hlen : tail.length = m := by rw [hperm.length_eq, List.length_range']
  have hnodup0 : (0 :: tail).Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hperm.nodup_iff.mpr (List.nodup_range')⟩
    intro h0; rw [hperm.mem_iff] at h0; simp at h0
  have ha_le : a ≤ m := by
    have ha_mem : a ∈ 0 :: tail := List.of_mem_zip hab |>.1
    simp only [List.mem_cons] at ha_mem
    rcases ha_mem with rfl | ha_t
    · omega
    · rw [hperm.mem_iff] at ha_t; simp at ha_t; omega
  have ha_lt : a < (cycleOf m tail).length := by rw [cycleOf_length]; omega
  rw [List.getD_eq_getElem _ _ ha_lt]
  simp only [cycleOf, List.getElem_map, List.getElem_range]
  -- Since (0 :: tail) is Nodup, find? returns some (a, b)!
  have hfind : ((0 :: tail).zip (tail ++ [0])).find? (fun e => decide (e.1 = a)) = some (a, b) := by
    have hnd_fst : (((0 :: tail).zip (tail ++ [0])).map Prod.fst).Nodup := by
      have hlen1 : (0 :: tail).length = (tail ++ [0]).length := by simp
      rw [List.map_fst_zip (le_of_eq hlen1)]
      exact hnodup0
    cases hf : ((0 :: tail).zip (tail ++ [0])).find? (fun e => decide (e.1 = a)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp hf (a, b) hab
      simp at this
    | some e =>
      have he_mem := List.mem_of_find?_eq_some hf
      have he_eq : e.1 = a := by simpa using List.find?_some hf
      rw [List.mem_iff_getElem] at hab he_mem
      rcases hab with ⟨i, hi, hi_eq⟩
      rcases he_mem with ⟨j, hj, hj_eq⟩
      have hij : i = j := by
        have h1 : (((0 :: tail).zip (tail ++ [0])).map Prod.fst)[i]'(by rw [List.length_map]; exact hi) =
            (((0 :: tail).zip (tail ++ [0])).map Prod.fst)[j]'(by rw [List.length_map]; exact hj) := by
          simp only [List.getElem_map, hi_eq, hj_eq, he_eq]
        exact (List.Nodup.getElem_inj_iff hnd_fst).mp h1
      subst hij
      rw [hi_eq] at hj_eq
      rw [hj_eq]
  rw [hfind]

lemma cycleOf_perm {m : ℕ} {tail : List ℕ} (hperm : tail.Perm (List.range' 1 m)) :
    (cycleOf m tail).Perm (List.range' 1 (m + 1)) := by
  have hlen : tail.length = m := by rw [hperm.length_eq, List.length_range']
  have hnodup0 : (0 :: tail).Nodup := by
    rw [List.nodup_cons]
    refine ⟨fun h0 => by rw [hperm.mem_iff] at h0; simp at h0,
      hperm.nodup_iff.mpr (List.nodup_range')⟩
  have hnodup1 : (tail ++ [0]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hperm.nodup_iff.mpr (List.nodup_range'), List.nodup_singleton 0, ?_⟩
    intro x hx y hy; simp only [List.mem_singleton] at hy; subst hy
    intro h0; subst h0; rw [hperm.mem_iff] at hx; simp at hx
  -- Every a ∈ [0..m] is in 0 :: tail, so (cycleOf m tail)[a] = b + 1 for the unique (a, b) ∈ arrows
  have hedge : ∀ a ≤ m, ∃ b, (a, b) ∈ (0 :: tail).zip (tail ++ [0]) := by
    intro a ha
    have ha_mem : a ∈ 0 :: tail := by
      rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hpos
      · simp
      · exact List.mem_cons_of_mem 0 (hperm.mem_iff.mpr (by rw [List.mem_range'_1]; omega))
    rw [List.mem_iff_getElem] at ha_mem
    rcases ha_mem with ⟨idx, hidx, rfl⟩
    have hidx' : idx < (tail ++ [0]).length := by simp at hidx ⊢; exact hidx
    refine ⟨(tail ++ [0])[idx]'hidx', ?_⟩
    rw [List.mem_iff_getElem]
    exact ⟨idx, by rw [List.length_zip]; omega, by simp⟩
  have hnodup_c : (cycleOf m tail).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a1, ha1⟩ ⟨a2, ha2⟩ heq
    rw [cycleOf_length] at ha1 ha2
    ext; dsimp only at heq ⊢
    rcases hedge a1 (by omega) with ⟨b1, hb1⟩
    rcases hedge a2 (by omega) with ⟨b2, hb2⟩
    have h1 := cycleOf_getD_edge hperm hb1
    have h2 := cycleOf_getD_edge hperm hb2
    rw [List.getD_eq_getElem _ _ (by rw [cycleOf_length]; exact ha1)] at h1
    rw [List.getD_eq_getElem _ _ (by rw [cycleOf_length]; exact ha2)] at h2
    have hb_eq : b1 = b2 := by omega
    subst hb_eq
    -- Since (tail ++ [0]) is Nodup, (a1, b1) and (a2, b1) must be at the same index in zip!
    rw [List.mem_iff_getElem] at hb1 hb2
    rcases hb1 with ⟨i, hi, hi_eq⟩
    rcases hb2 with ⟨j, hj, hj_eq⟩
    have hij : i = j := by
      have hlen1 : (tail ++ [0]).length ≤ (0 :: tail).length := by simp
      have hnd_snd : (((0 :: tail).zip (tail ++ [0])).map Prod.snd).Nodup := by
        rw [List.map_snd_zip hlen1]; exact hnodup1
      have h1' : (((0 :: tail).zip (tail ++ [0])).map Prod.snd)[i]'(by rw [List.length_map]; exact hi) =
          (((0 :: tail).zip (tail ++ [0])).map Prod.snd)[j]'(by rw [List.length_map]; exact hj) := by
        simp only [List.getElem_map, hi_eq, hj_eq]
      exact (List.Nodup.getElem_inj_iff hnd_snd).mp h1'
    subst hij
    rw [hi_eq] at hj_eq
    exact (Prod.mk.inj hj_eq).1
  have hmem_c : ∀ x ∈ cycleOf m tail, x ∈ List.range' 1 (m + 1) := by
    intro x hx
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨a, ha, rfl⟩
    rw [cycleOf_length] at ha
    rcases hedge a (by omega) with ⟨b, hb⟩
    have h1 := cycleOf_getD_edge hperm hb
    rw [List.getD_eq_getElem _ _ (by rw [cycleOf_length]; exact ha)] at h1
    rw [h1]
    have hb_mem : b ∈ tail ++ [0] := (List.of_mem_zip hb).2
    simp only [List.mem_append, List.mem_singleton] at hb_mem
    rcases hb_mem with hb_t | rfl
    · rw [hperm.mem_iff, List.mem_range'_1] at hb_t; rw [List.mem_range'_1]; omega
    · rw [List.mem_range'_1]; omega
  have htoFinset : (cycleOf m tail).toFinset = (List.range' 1 (m + 1)).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hmem_c x hx
    · rw [List.toFinset_card_of_nodup hnodup_c, List.toFinset_card_of_nodup (List.nodup_range'),
        cycleOf_length, List.length_range']
  rw [List.perm_ext_iff_of_nodup hnodup_c (List.nodup_range')]
  intro x
  simpa only [List.mem_toFinset] using Finset.ext_iff.mp htoFinset x

lemma standardCycle_cycleOf {m : ℕ} {tail : List ℕ} (hperm : tail.Perm (List.range' 1 m)) :
    standardCycle (cycleOf m tail) = 1 :: tail.map (· + 1) := by
  have hlen : tail.length = m := by rw [hperm.length_eq, List.length_range']
  have hiter : ∀ i (hi : i < m + 1),
      (fun x : ℕ => (cycleOf m tail).getD (x - 1) 0)^[i] 1 = (0 :: tail)[i]'(by simp only [List.length_cons, hlen]; exact hi) + 1 := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      rw [Function.iterate_succ_apply', ih (by omega)]
      simp only [Nat.add_sub_cancel]
      have hedge : ((0 :: tail)[i]'(by simp [hlen]; omega), (tail ++ [0])[i]'(by simp [hlen]; omega)) ∈
          (0 :: tail).zip (tail ++ [0]) := by
        rw [List.mem_iff_getElem]
        exact ⟨i, by simp [hlen]; omega, by simp⟩
      rw [cycleOf_getD_edge hperm hedge]
      have hidx_eq : (tail ++ [0])[i]'(by simp only [List.length_append, List.length_singleton, hlen]; omega) = (0 :: tail)[i + 1]'(by simp only [List.length_cons, hlen]; exact hi) := by
        rw [List.getElem_append_left (by omega)]
        rfl
      rw [hidx_eq]
  apply List.ext_getElem (by simp [standardCycle, cycleOf_length, hlen])
  intro i hi1 hi2
  simp only [standardCycle, cycleOf_length, List.length_map, List.length_range] at hi1
  simp only [standardCycle, cycleOf_length, List.getElem_map, List.getElem_range]
  rw [hiter i hi1]
  cases i with
  | zero => rfl
  | succ i => simp

lemma not_containsDecreasing_three_one_cons_map_succ (tail : List ℕ) :
    ¬ containsDecreasing 3 (1 :: tail.map (· + 1)) ↔ ¬ containsDecreasing 3 tail := by
  apply not_congr
  constructor
  · rintro ⟨e, hsub, hlen, hdec⟩
    rcases List.length_eq_three.mp hlen with ⟨a, b, c, rfl⟩
    have hdec' : (b < a ∧ c < a) ∧ c < b := by simpa using hdec
    have hab : b < a := hdec'.1.1
    have hbc : c < b := hdec'.2
    have ha_ne1 : a ≠ 1 := by
      -- Since c ∈ 1 :: tail.map (· + 1), c ≥ 1, so a ≥ 3!
      have hc_mem : c ∈ 1 :: tail.map (· + 1) := hsub.subset (by simp)
      simp only [List.mem_cons, List.mem_map] at hc_mem
      rcases hc_mem with rfl | ⟨_, _, rfl⟩ <;> omega
    have hsub' : List.Sublist [a, b, c] (tail.map (· + 1)) := by
      cases hsub with
      | cons _ hs => exact hs
      | cons_cons _ _ => exact absurd rfl ha_ne1
    rw [List.sublist_map_iff] at hsub'
    rcases hsub' with ⟨e', he'_sub, he'_map⟩
    have hlen' : e'.length = 3 := by
      have := (congrArg List.length he'_map).symm; simpa using this
    rcases List.length_eq_three.mp hlen' with ⟨x, y, z, rfl⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at he'_map
    rcases he'_map with ⟨rfl, rfl, rfl⟩
    exact ⟨[x, y, z], he'_sub, rfl, by simp; omega⟩
  · rintro ⟨e, hsub, hlen, hdec⟩
    rcases List.length_eq_three.mp hlen with ⟨x, y, z, rfl⟩
    have hdec' : (y < x ∧ z < x) ∧ z < y := by simpa using hdec
    have hxy : y < x := hdec'.1.1
    have hyz : z < y := hdec'.2
    refine ⟨[x + 1, y + 1, z + 1], List.Sublist.cons 1 (hsub.map (· + 1)), rfl, by simp; omega⟩

lemma eq_cycleOf_of_standardCycle_perm {m : ℕ} {p : List ℕ}
    (hp : p.Perm (List.range' 1 (m + 1)))
    (hcyc : (standardCycle p).Perm (List.range' 1 (m + 1))) :
    ∃ tail : List ℕ, tail.Perm (List.range' 1 m) ∧
      standardCycle p = 1 :: tail.map (· + 1) ∧ p = cycleOf m tail := by
  have hplen : p.length = m + 1 := by rw [hp.length_eq, List.length_range']
  have hclen : (standardCycle p).length = m + 1 := by simp [standardCycle, hplen]
  have hc0 : (standardCycle p)[0]'(by omega) = 1 := by simp [standardCycle]
  let tail := (standardCycle p).tail.map (· - 1)
  have hc_eq : standardCycle p = 1 :: tail.map (· + 1) := by
    have h1 : standardCycle p = 1 :: (standardCycle p).tail := by
      cases h : standardCycle p with
      | nil => simp [h] at hclen
      | cons x t =>
        have : x = 1 := by simpa [h] using hc0
        subst this; rfl
    conv_lhs => rw [h1]
    congr 1
    simp only [tail, List.map_map]
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, Function.comp_apply]
    have hy_mem : (standardCycle p).tail[i]'hi1 ∈ List.range' 1 (m + 1) :=
      hcyc.mem_iff.mp (List.mem_of_mem_tail (List.getElem_mem hi1))
    rw [List.mem_range'_1] at hy_mem
    omega
  have htail_perm : tail.Perm (List.range' 1 m) := by
    have h1 : (1 :: tail.map (· + 1)).Perm (1 :: (List.range' 1 m).map (· + 1)) := by
      rw [← hc_eq]
      have hr : List.range' 1 (m + 1) = 1 :: (List.range' 1 m).map (· + 1) := by
        rw [List.range'_succ]
        congr 1
        apply List.ext_getElem (by simp)
        intro i hi1 hi2
        simp; omega
      rwa [← hr]
    have h2 : (tail.map (· + 1)).Perm ((List.range' 1 m).map (· + 1)) := (List.perm_cons 1).mp h1
    have h3 := h2.map (· - 1)
    simpa [List.map_map, Function.comp_def] using h3
  have hp_eq : p = cycleOf m tail := by
    -- Show for every i < m + 1, p[c[i] - 1] = c[(i + 1) % (m + 1)], matching cycleOf m tail!
    have hstep : ∀ i (hi : i < m + 1),
        p.getD ((standardCycle p)[i]'(by omega) - 1) 0 =
          (standardCycle p)[(i + 1) % (m + 1)]'(by rw [hclen]; exact Nat.mod_lt _ (by omega)) := by
      intro i hi
      by_cases hlt : i + 1 < m + 1
      · simp only [Nat.mod_eq_of_lt hlt]
        simp only [standardCycle, hplen, List.getElem_map, List.getElem_range]
        rw [← Function.iterate_succ_apply' (fun x => p.getD (x - 1) 0) i 1]
      · have hi_last : i = m := by omega
        simp only [hi_last, Nat.mod_self, hc0]
        -- Let y := p.getD ((standardCycle p)[m] - 1) 0. Since p is a perm of [1..m+1], y ∈ [1..m+1].
        -- If y = c[j] with j ≥ 1, then y = p(c[j-1]) = p(c[m]), contradicting p.Nodup!
        let y := p.getD ((standardCycle p)[m]'(by omega) - 1) 0
        have hcm_mem : (standardCycle p)[m]'(by omega) ∈ List.range' 1 (m + 1) :=
          hcyc.mem_iff.mp (List.getElem_mem _)
        have hcm_rng : 1 ≤ (standardCycle p)[m]'(by omega) ∧ (standardCycle p)[m]'(by omega) ≤ m + 1 := by
          simp at hcm_mem; omega
        have hy_mem : y ∈ List.range' 1 (m + 1) := by
          rw [← hp.mem_iff]
          show p.getD ((standardCycle p)[m]'(by omega) - 1) 0 ∈ p
          rw [List.getD_eq_getElem _ _ (by omega)]
          exact List.getElem_mem _
        have hy_cyc : y ∈ standardCycle p := hcyc.mem_iff.mpr hy_mem
        rw [List.mem_iff_getElem] at hy_cyc
        rcases hy_cyc with ⟨j, hj, hjy⟩
        cases j with
        | zero => exact hjy.symm.trans hc0
        | succ j =>
          exfalso
          have hj_lt : j < m := by omega
          have hprev : p.getD ((standardCycle p)[j]'(by omega) - 1) 0 = y := by
            rw [← hjy]
            simp only [standardCycle, hplen, List.getElem_map, List.getElem_range]
            rw [← Function.iterate_succ_apply' (fun x => p.getD (x - 1) 0) j 1]
          have hcj_mem : (standardCycle p)[j]'(by omega) ∈ List.range' 1 (m + 1) :=
            hcyc.mem_iff.mp (List.getElem_mem _)
          have hcj_rng : 1 ≤ (standardCycle p)[j]'(by omega) ∧ (standardCycle p)[j]'(by omega) ≤ m + 1 := by
            simp at hcj_mem; omega
          have hnd_p : p.Nodup := hp.nodup_iff.mpr (List.nodup_range')
          have hnd_c : (standardCycle p).Nodup := hcyc.nodup_iff.mpr (List.nodup_range')
          have heq_p : p[(standardCycle p)[j]'(by omega) - 1]'(by omega) =
              p[(standardCycle p)[m]'(by omega) - 1]'(by omega) := by
            rw [← List.getD_eq_getElem p 0 (by omega), ← List.getD_eq_getElem p 0 (by omega)]
            exact hprev
          have hidx_eq : (standardCycle p)[j]'(by omega) - 1 = (standardCycle p)[m]'(by omega) - 1 :=
            (List.Nodup.getElem_inj_iff hnd_p).mp heq_p
          have hc_eq' : (standardCycle p)[j]'(by omega) = (standardCycle p)[m]'(by omega) := by omega
          have hjm : j = m := (List.Nodup.getElem_inj_iff hnd_c).mp hc_eq'
          omega
    apply List.ext_getElem (by rw [hplen, cycleOf_length])
    intro a ha1 ha2
    rw [hplen] at ha1
    have ha_mem : a + 1 ∈ standardCycle p := hcyc.mem_iff.mpr (by simp; omega)
    rw [List.mem_iff_getElem] at ha_mem
    rcases ha_mem with ⟨i, hi, hci⟩
    rw [hclen] at hi
    have h1 := hstep i hi
    rw [hci, Nat.add_sub_cancel, List.getD_eq_getElem _ _ (by omega)] at h1
    have h2 : (cycleOf m tail)[a]'ha2 = (standardCycle p)[(i + 1) % (m + 1)]'(by rw [hclen]; exact Nat.mod_lt _ (by omega)) := by
      rw [← List.getD_eq_getElem _ _ ha2]
      have hlen_t : tail.length = m := by rw [htail_perm.length_eq, List.length_range']
      have hi_c : i < (0 :: tail).length := by simp only [List.length_cons, hlen_t]; exact hi
      have hi_a : i < (tail ++ [0]).length := by simp only [List.length_append, List.length_singleton, hlen_t]; exact hi
      have ha_eq : (0 :: tail)[i]'hi_c = a := by
        have hci' : (1 :: tail.map (· + 1))[i]'(by simp [hlen_t]; omega) = a + 1 := by
          simpa [hc_eq] using hci
        cases i with
        | zero => simp only [List.getElem_cons_zero] at hci' ⊢; omega
        | succ j => simp only [List.getElem_cons_succ, List.getElem_map] at hci' ⊢; omega
      have hb_eq : (tail ++ [0])[i]'hi_a + 1 =
          (standardCycle p)[(i + 1) % (m + 1)]'(by rw [hclen]; exact Nat.mod_lt _ (by omega)) := by
        have hsc_get : ∀ k (hk : k < m + 1),
            (standardCycle p)[k]'(by rw [hclen]; exact hk) = (1 :: tail.map (· + 1))[k]'(by simp [hlen_t]; omega) := by
          intro k hk; simp only [hc_eq]
        rw [hsc_get _ (Nat.mod_lt _ (by omega))]
        by_cases hlt : i + 1 < m + 1
        · simp only [Nat.mod_eq_of_lt hlt]
          rw [List.getElem_append_left (by omega)]
          simp
        · have him : i = m := by omega
          subst him
          simp only [Nat.mod_self]
          rw [List.getElem_append_right (by omega)]
          simp [hlen_t]
      have hedge : (a, (tail ++ [0])[i]'hi_a) ∈ (0 :: tail).zip (tail ++ [0]) := by
        rw [← ha_eq, List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_zip]; omega, by simp⟩
      rw [cycleOf_getD_edge htail_perm hedge, hb_eq]
    rw [h1, h2]
  exact ⟨tail, htail_perm, hc_eq, hp_eq⟩

-- ============================================================
-- Part 5: chainCounts <-> containsDecreasing k p
-- ============================================================

def IsDecChain (arrows : List (ℕ × ℕ)) (ch : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ ch, e ∈ arrows) ∧ ch.Pairwise (fun f e => f.1 < e.1 ∧ e.2 < f.2)

lemma chainCounts_length (arrows : List (ℕ × ℕ)) (r : ℕ) :
    (chainCounts arrows r).length = arrows.length := by
  induction r with
  | zero => simp [chainCounts]
  | succ r _ => simp [chainCounts]

lemma chainCounts_pos_iff (arrows : List (ℕ × ℕ)) (r : ℕ) :
    ∀ j (hj : j < arrows.length),
      0 < (chainCounts arrows r)[j]'(by rw [chainCounts_length]; exact hj) ↔
        ∃ ch : List (ℕ × ℕ), ∃ (hlen : ch.length = r + 1), IsDecChain arrows ch ∧
          ch.getLast (by intro h; simp [h] at hlen) = arrows[j]'hj := by
  induction r with
  | zero =>
    intro j hj
    simp only [chainCounts, List.getElem_replicate, zero_lt_one, true_iff]
    exact ⟨[arrows[j]'hj], rfl, ⟨by simp, by simp⟩, rfl⟩
  | succ r ih =>
    intro j hj
    simp only [chainCounts, List.getElem_map]
    have hsum_pos : ∀ l : List ℕ, 0 < l.sum ↔ ∃ x ∈ l, 0 < x := fun l => by
      rw [Nat.pos_iff_ne_zero, ne_eq, List.sum_eq_zero_iff]
      push Not
      exact exists_congr fun x => and_congr_right fun _ => Nat.pos_iff_ne_zero.symm
    rw [hsum_pos]
    constructor
    · rintro ⟨c, hc_mem, hc_pos⟩
      rw [List.mem_map] at hc_mem
      rcases hc_mem with ⟨⟨f, cnt⟩, hfc_mem, rfl⟩
      split_ifs at hc_pos with hrel
      · rw [List.mem_iff_getElem] at hfc_mem
        rcases hfc_mem with ⟨i, hi, hi_eq⟩
        simp only [List.length_zip, chainCounts_length, min_self] at hi
        simp only [List.getElem_zip, Prod.mk.injEq] at hi_eq
        rcases hi_eq with ⟨rfl, rfl⟩
        rcases (ih i hi).mp hc_pos with ⟨ch, hlen, ⟨hmem, hpw⟩, hlast⟩
        refine ⟨ch ++ [arrows[j]'hj], by simp [hlen], ⟨?_, ?_⟩, by simp⟩
        · intro e he; simp only [List.mem_append, List.mem_singleton] at he
          rcases he with he | rfl
          · exact hmem e he
          · exact List.getElem_mem hj
        · rw [List.pairwise_append]
          refine ⟨hpw, List.pairwise_singleton _ _, ?_⟩
          intro x hx y hy
          simp only [List.mem_singleton] at hy; subst hy
          -- Either x = ch.getLast or x appears before ch.getLast in ch!
          have hne : ch ≠ [] := by intro h; simp [h] at hlen
          have hsplit : ch = ch.dropLast ++ [ch.getLast hne] := (List.dropLast_append_getLast hne).symm
          rw [hsplit, List.mem_append, List.mem_singleton] at hx
          rcases hx with hx_dl | rfl
          · rw [hsplit, List.pairwise_append] at hpw
            have hxl := hpw.2.2 x hx_dl (ch.getLast hne) (by simp)
            rw [hlast] at hxl
            exact ⟨lt_trans hxl.1 hrel.1, lt_trans hrel.2 hxl.2⟩
          · rw [hlast]; exact hrel
      · omega
    · rintro ⟨ch, hlen, ⟨hmem, hpw⟩, hlast⟩
      have hne : ch ≠ [] := by intro h; simp [h] at hlen
      let pref := ch.dropLast
      have hch_eq : ch = pref ++ [arrows[j]'hj] := by
        rw [← hlast]; exact (List.dropLast_append_getLast hne).symm
      have hpref_len : pref.length = r + 1 := by
        have := congrArg List.length hch_eq; simp at this; omega
      have hpref_ne : pref ≠ [] := by intro h; simp [h] at hpref_len
      have hlast_pref_mem : pref.getLast hpref_ne ∈ arrows :=
        hmem _ (by rw [hch_eq]; exact List.mem_append_left _ (List.getLast_mem hpref_ne))
      rw [List.mem_iff_getElem] at hlast_pref_mem
      rcases hlast_pref_mem with ⟨i, hi, hi_eq⟩
      have hpw_split := List.pairwise_append.mp (hch_eq ▸ hpw)
      have hrel : (arrows[i]'hi).1 < (arrows[j]'hj).1 ∧ (arrows[j]'hj).2 < (arrows[i]'hi).2 := by
        rw [hi_eq]
        exact hpw_split.2.2 _ (List.getLast_mem hpref_ne) _ (by simp)
      have hcnt_pos : 0 < (chainCounts arrows r)[i]'(by rw [chainCounts_length]; exact hi) :=
        (ih i hi).mpr ⟨pref, hpref_len, ⟨fun e he => hmem e (by rw [hch_eq]; exact List.mem_append_left _ he),
          hpw_split.1⟩, hi_eq.symm⟩
      refine ⟨(chainCounts arrows r)[i]'(by rw [chainCounts_length]; exact hi), ?_, hcnt_pos⟩
      rw [List.mem_map]
      refine ⟨(arrows[i]'hi, (chainCounts arrows r)[i]'(by rw [chainCounts_length]; exact hi)), ?_, by simp [hrel]⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [chainCounts_length, hi], by simp⟩

lemma chainCounts_sum_eq_zero_iff_not_containsDecreasing {m k : ℕ} (hk : 1 ≤ k)
    {P V : Finset ℕ} (hpv : (P, V) ∈ validPairs m) :
    (chainCounts (edges m P V) (k - 1)).sum = 0 ↔
      ¬ containsDecreasing k (cycleOf m (tailOf m P V)) := by
  let tail := tailOf m P V
  let arrows := edges m P V
  let p := cycleOf m tail
  have hperm : tail.Perm (List.range' 1 m) := tailOf_perm hpv
  have hlen : tail.length = m := by rw [hperm.length_eq, List.length_range']
  have hplen : p.length = m + 1 := cycleOf_length m tail
  -- Helper: (a, b) ∈ arrows ↔ a < m + 1 ∧ p[a] = b + 1
  have hedges_iff : ∀ a b : ℕ, (a, b) ∈ arrows ↔ ∃ (ha : a < p.length), p[a]'ha = b + 1 := by
    intro a b
    constructor
    · intro hab
      have ha_mem : a ∈ 0 :: tail := (List.of_mem_zip hab).1
      have ha_le : a ≤ m := by
        simp only [List.mem_cons] at ha_mem
        rcases ha_mem with rfl | ht
        · omega
        · rw [hperm.mem_iff] at ht; simp at ht; omega
      have ha : a < p.length := by rw [hplen]; omega
      refine ⟨ha, ?_⟩
      have h1 := cycleOf_getD_edge hperm hab
      rwa [List.getD_eq_getElem _ _ ha] at h1
    · rintro ⟨ha, hpa⟩
      rw [hplen] at ha
      have ha_mem : a ∈ 0 :: tail := by
        rcases eq_or_lt_of_le (Nat.zero_le a) with rfl | hpos
        · simp
        · exact List.mem_cons_of_mem 0 (hperm.mem_iff.mpr (by rw [List.mem_range'_1]; omega))
      rw [List.mem_iff_getElem] at ha_mem
      rcases ha_mem with ⟨idx, hidx, rfl⟩
      have hidx' : idx < (tail ++ [0]).length := by simp at hidx ⊢; exact hidx
      have hab : ((0 :: tail)[idx]'hidx, (tail ++ [0])[idx]'hidx') ∈ arrows := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by change idx < ((0 :: tail).zip (tail ++ [0])).length; rw [List.length_zip]; omega, by simp [arrows, edges_eq_tailOf, tail]⟩
      have h1 := cycleOf_getD_edge hperm hab
      rw [List.getD_eq_getElem _ _ (by rw [hplen]; exact ha)] at h1
      have hb_eq : (tail ++ [0])[idx]'hidx' = b := by
        change p[(0 :: tail)[idx]'hidx]'(by rw [hplen]; exact ha) = (tail ++ [0])[idx]'hidx' + 1 at h1
        rw [hpa] at h1
        omega
      rwa [hb_eq] at hab
  -- Sum = 0 ↔ no element > 0 ↔ no IsDecChain of length k
  have hsum0 : (chainCounts arrows (k - 1)).sum = 0 ↔
      ¬ ∃ ch : List (ℕ × ℕ), ch.length = k ∧ IsDecChain arrows ch := by
    rw [List.sum_eq_zero_iff]
    constructor
    · rintro h ⟨ch, hlen_ch, hdec_ch⟩
      have hne : ch ≠ [] := by intro h0; simp [h0] at hlen_ch; omega
      have hlast_mem : ch.getLast hne ∈ arrows := hdec_ch.1 _ (List.getLast_mem hne)
      rw [List.mem_iff_getElem] at hlast_mem
      rcases hlast_mem with ⟨j, hj, hj_eq⟩
      have hpos : 0 < (chainCounts arrows (k - 1))[j]'(by rw [chainCounts_length]; exact hj) :=
        (chainCounts_pos_iff arrows (k - 1) j hj).mpr ⟨ch, by omega, hdec_ch, hj_eq.symm⟩
      have hzero := h _ (List.getElem_mem (by rw [chainCounts_length]; exact hj))
      omega
    · intro hno x hx
      rw [List.mem_iff_getElem] at hx
      rcases hx with ⟨j, hj, rfl⟩
      rw [chainCounts_length] at hj
      by_contra hne0
      rcases (chainCounts_pos_iff arrows (k - 1) j hj).mp (by omega) with ⟨ch, hlen_ch, hdec_ch, _⟩
      exact hno ⟨ch, by omega, hdec_ch⟩
  rw [hsum0]
  apply not_congr
  constructor
  · rintro ⟨ch, hlen_ch, hmem, hpw⟩
    -- ch.map (fun e => e.2 + 1) is a decreasing sublist of p of length k!
    refine ⟨ch.map (fun e => e.2 + 1), ?_, by simp [hlen_ch], ?_⟩
    · -- Prove sublist from strictly increasing indices in p
      have hsub : ∀ (l : List (ℕ × ℕ)),
          (∀ e ∈ l, ∃ (ha : e.1 < p.length), p[e.1]'ha = e.2 + 1) →
          l.Pairwise (fun f e => f.1 < e.1) →
          List.Sublist (l.map (fun e => e.2 + 1)) p := by
        -- Prove stronger: if all e.1 ≥ start, then l.map (·.2 + 1) List.Sublist p.drop start
        have hdrop : ∀ (start : ℕ) (l : List (ℕ × ℕ)),
            (∀ e ∈ l, start ≤ e.1 ∧ ∃ (ha : e.1 < p.length), p[e.1]'ha = e.2 + 1) →
            l.Pairwise (fun f e => f.1 < e.1) →
            List.Sublist (l.map (fun e => e.2 + 1)) (p.drop start) := by
          intro start l
          induction l generalizing start with
          | nil => intro _ _; exact List.nil_sublist _
          | cons e t ih =>
            intro hall hpw'
            rcases hall e (by simp) with ⟨hge, ha, hpa⟩
            rw [List.pairwise_cons] at hpw'
            have ht : List.Sublist (t.map (fun x => x.2 + 1)) (p.drop (e.1 + 1)) := by
              apply ih (e.1 + 1)
              · intro x hx
                rcases hall x (List.mem_cons_of_mem e hx) with ⟨_, hxa, hxpa⟩
                exact ⟨hpw'.1 x hx, hxa, hxpa⟩
              · exact hpw'.2
            have hsplit : p.drop start = (p.drop start).take (e.1 - start) ++ p[e.1]'ha :: p.drop (e.1 + 1) := by
              have hlt : e.1 - start < (p.drop start).length := by simp; omega
              conv_lhs => rw [← List.take_append_drop (e.1 - start) (p.drop start)]
              congr 1
              rw [List.drop_eq_getElem_cons hlt]
              simp only [List.getElem_drop, List.drop_drop, show start + (e.1 - start) = e.1 by omega,
                show start + (e.1 - start + 1) = e.1 + 1 by omega]
            rw [hsplit, List.map_cons, ← hpa]
            exact List.sublist_append_of_sublist_right (List.Sublist.cons_cons _ ht)
        intro l hall hpw'
        simpa using hdrop 0 l (fun e he => ⟨Nat.zero_le _, hall e he⟩) hpw'
      exact hsub ch (fun e he => (hedges_iff e.1 e.2).mp (hmem e he)) (hpw.imp fun h => h.1)
    · rw [List.pairwise_map]
      exact hpw.imp fun h => by omega
  · rintro ⟨entries, hsub, hlen_e, hdec_e⟩
    have hex_ch : ∀ (l entries : List ℕ) (offset : ℕ),
        List.Sublist entries l →
        entries.Pairwise (fun a b => b < a) →
        ∃ ch : List (ℕ × ℕ), ch.map Prod.snd = entries ∧
          (∀ e ∈ ch, offset ≤ e.1 ∧ ∃ (hi : e.1 - offset < l.length), l[e.1 - offset]'hi = e.2) ∧
          ch.Pairwise (fun f e => f.1 < e.1 ∧ e.2 < f.2) := by
      intro l
      induction l with
      | nil =>
        intro entries offset hs _
        rw [List.sublist_nil.mp hs]
        exact ⟨[], rfl, by simp, by simp⟩
      | cons x t ih =>
        intro entries offset hs hpw'
        cases hs with
        | cons _ hs' =>
          rcases ih entries (offset + 1) hs' hpw' with ⟨ch, hmap', hall', hpw_ch⟩
          refine ⟨ch, hmap', ?_, hpw_ch⟩
          intro e he
          rcases hall' e he with ⟨hge, hi, heq⟩
          refine ⟨by omega, by simp; omega, ?_⟩
          have hsub1 : e.1 - offset = (e.1 - (offset + 1)) + 1 := by omega
          simpa [hsub1] using heq
        | cons_cons _ hs' =>
          rw [List.pairwise_cons] at hpw'
          rcases ih _ (offset + 1) hs' hpw'.2 with ⟨ch, hmap', hall', hpw_ch⟩
          refine ⟨(offset, x) :: ch, by simp [hmap'], ?_, ?_⟩
          · intro e he
            simp only [List.mem_cons] at he
            rcases he with rfl | he
            · exact ⟨le_rfl, by simp, by simp⟩
            · rcases hall' e he with ⟨hge, hi, heq⟩
              refine ⟨by omega, by simp; omega, ?_⟩
              have hsub1 : e.1 - offset = (e.1 - (offset + 1)) + 1 := by omega
              simpa [hsub1] using heq
          · rw [List.pairwise_cons]
            refine ⟨?_, hpw_ch⟩
            intro e he
            rcases hall' e he with ⟨hge, hi, heq⟩
            have he2_mem : e.2 ∈ ch.map Prod.snd := List.mem_map.mpr ⟨e, he, rfl⟩
            rw [hmap'] at he2_mem
            exact ⟨by omega, hpw'.1 e.2 he2_mem⟩
    rcases hex_ch p entries 0 hsub hdec_e with ⟨ch, hmap, hall, hpw_ch⟩
    -- Shift ch.2 by -1 since every entry of p is in [1..m+1]
    have hpos_ch : ∀ e ∈ ch, 1 ≤ e.2 := by
      intro e he
      rcases hall e he with ⟨_, hi, heq⟩
      have hmem_p : e.2 ∈ p := by rw [← heq]; exact List.getElem_mem _
      have hmem_r := (cycleOf_perm hperm).mem_iff.mp hmem_p
      simp at hmem_r; omega
    refine ⟨ch.map (fun e => (e.1, e.2 - 1)), ?_, ?_, ?_⟩
    · have := congrArg List.length hmap; simp at this; simp [this, hlen_e]
    · intro f hf
      rw [List.mem_map] at hf
      rcases hf with ⟨e, he, rfl⟩
      rcases hall e he with ⟨_, hi, heq⟩
      have hpos := hpos_ch e he
      rw [hedges_iff]
      exact ⟨by simpa using hi, by simpa [show e.2 - 1 + 1 = e.2 by omega] using heq⟩
    · rw [List.pairwise_map]
      apply hpw_ch.imp_of_mem
      intro a b ha hb ⟨h1, h2⟩
      have ha1 := hpos_ch a ha
      have hb1 := hpos_ch b hb
      exact ⟨h1, by omega⟩

-- ============================================================
-- Part 6: Exact count = subsetSum m k, and 6-class pigeonhole for k >= 6
-- ============================================================

lemma subsetSum_eq_card_validPairs_filter (m k : ℕ) :
    subsetSum m k =
      ((validPairs m).filter fun pv => (chainCounts (edges m pv.1 pv.2) (k - 1)).sum = 0).card := by
  classical
  simp only [subsetSum, validPairs]
  rw [Finset.card_filter, Finset.sum_filter, Finset.sum_map, Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro P _
  apply Finset.sum_congr rfl
  intro V _
  change (if (P.sort.zip V.sort).all (fun pair => decide (pair.1 < pair.2)) = true then if (chainCounts (edges m P V) (k - 1)).sum = 0 then 1 else 0 else 0) = if (P.sort.zip V.sort).all (fun pair => decide (pair.1 < pair.2)) = true then if (chainCounts (edges m P V) (k - 1)).sum = 0 then 1 else 0 else 0
  rfl

lemma avoiders_ncard_eq_subsetSum {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (avoiders n k).ncard = subsetSum (n - 1) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [subsetSum_eq_card_validPairs_filter]
  let S := (validPairs m).filter fun pv => (chainCounts (edges m pv.1 pv.2) (k - 1)).sum = 0
  have hEq : avoiders (m + 1) k = (S.image fun pv => cycleOf m (tailOf m pv.1 pv.2) : Set (List ℕ)) := by
    ext p
    simp only [avoiders, Set.mem_ofPred_eq, Finset.coe_image, Set.mem_image, Finset.mem_coe, S,
      Finset.mem_filter]
    constructor
    · rintro ⟨hp, hcyc, hndec_k, hndec_3⟩
      rcases eq_cycleOf_of_standardCycle_perm hp hcyc with ⟨tail, htail_perm, hc_eq, hp_eq⟩
      rw [hc_eq, not_containsDecreasing_three_one_cons_map_succ] at hndec_3
      have hsurj := tail_eq_tailOf_of_avoid_321 htail_perm hndec_3
      dsimp only at hsurj
      set P := (Finset.Icc 1 m).filter fun i => i < tail.getD (i - 1) 0
      set V := P.image fun i => tail.getD (i - 1) 0
      refine ⟨(P, V), ⟨hsurj.1, ?_⟩, ?_⟩
      · rw [chainCounts_sum_eq_zero_iff_not_containsDecreasing hk hsurj.1]
        rw [← hsurj.2, ← hp_eq]
        exact hndec_k
      · rw [← hsurj.2, ← hp_eq]
    · rintro ⟨⟨P, V⟩, ⟨hpv, hsum0⟩, rfl⟩
      have htail_perm := tailOf_perm hpv
      have hp_perm := cycleOf_perm htail_perm
      have hsc := standardCycle_cycleOf htail_perm
      refine ⟨hp_perm, ?_, (chainCounts_sum_eq_zero_iff_not_containsDecreasing hk hpv).mp hsum0, ?_⟩
      · rw [hsc]
        have hr : List.range' 1 (m + 1) = 1 :: (List.range' 1 m).map (· + 1) := by
          rw [List.range'_succ]; congr 1
          apply List.ext_getElem (by simp); intro i _ _; simp; omega
        rw [hr]
        exact (List.perm_cons 1).mpr (htail_perm.map (· + 1))
      · rw [hsc, not_containsDecreasing_three_one_cons_map_succ]
        exact tailOf_not_containsDecreasing_three hpv
  rw [hEq, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro ⟨P1, V1⟩ h1 ⟨P2, V2⟩ h2 heq
  simp only [Finset.mem_coe, S, Finset.mem_filter] at h1 h2
  have hsc := congrArg standardCycle heq
  rw [standardCycle_cycleOf (tailOf_perm h1.1), standardCycle_cycleOf (tailOf_perm h2.1)] at hsc
  have hmap : (tailOf m P1 V1).map (· + 1) = (tailOf m P2 V2).map (· + 1) := List.cons.inj hsc |>.2
  have htail_eq : tailOf m P1 V1 = tailOf m P2 V2 := by
    have := congrArg (List.map (· - 1)) hmap
    simpa [List.map_map, Function.comp_def] using this
  have hP1 := (mem_validPairs m P1 V1).mp h1.1
  have hP2 := (mem_validPairs m P2 V2).mp h2.1
  have hPeq : P1 = P2 := by
    ext i
    constructor
    · intro hi
      have hiI := Finset.mem_Icc.mp (hP1.1 hi)
      have hlt := (tailOf_excedance_iff h1.1 hiI.1 hiI.2).mpr hi
      have hlt' : i < (tailOf m P2 V2)[i - 1]'(by rw [tailOf_length]; omega) := by
        simpa [htail_eq] using hlt
      exact (tailOf_excedance_iff h2.1 hiI.1 hiI.2).mp hlt'
    · intro hi
      have hiI := Finset.mem_Icc.mp (hP2.1 hi)
      have hlt := (tailOf_excedance_iff h2.1 hiI.1 hiI.2).mpr hi
      have hlt' : i < (tailOf m P1 V1)[i - 1]'(by rw [tailOf_length]; omega) := by
        simpa [← htail_eq] using hlt
      exact (tailOf_excedance_iff h1.1 hiI.1 hiI.2).mp hlt'
  subst hPeq
  have hV_eq : ∀ P V, (P, V) ∈ validPairs m →
      V = P.image (fun i => (tailOf m P V).getD (i - 1) 0) := by
    intro P V hpv
    have hPsub := ((mem_validPairs m P V).mp hpv).1
    have hcard := ((mem_validPairs m P V).mp hpv).2.2.1
    have hlenV : (V.sort (· ≤ ·)).length = V.card := Finset.length_sort (r := (· ≤ ·))
    ext y
    rw [Finset.mem_image]
    constructor
    · intro hyV
      have hy_sort : y ∈ V.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hyV
      rw [List.mem_iff_getElem] at hy_sort
      rcases hy_sort with ⟨r, hr, rfl⟩
      have hrP : r < (P.sort (· ≤ ·)).length := by rw [Finset.length_sort, hcard, ← hlenV]; exact hr
      let i := (P.sort (· ≤ ·))[r]'hrP
      have hiP : i ∈ P := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hrP)
      have hiI := Finset.mem_Icc.mp (hPsub hiP)
      refine ⟨i, hiP, ?_⟩
      rw [List.getD_eq_getElem _ _ (by rw [tailOf_length]; omega), tailOf_getElem m P V (by omega)]
      simp only [show i - 1 + 1 = i by omega, hiP, ↓reduceIte]
      have hcard_r : (P.filter (· < i)).card = r := by
        have hltP := finset_sort_pairwise_lt P
        have hsub : P.filter (· < i) = (Finset.range r).image (fun t => (P.sort (· ≤ ·)).getD t 0) := by
          ext x; rw [Finset.mem_filter, Finset.mem_image]; constructor
          · rintro ⟨hxP, hxi⟩
            have hx_s : x ∈ P.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).mpr hxP
            rw [List.mem_iff_getElem] at hx_s; rcases hx_s with ⟨t, ht, rfl⟩
            refine ⟨t, Finset.mem_range.mpr ?_, by rw [List.getD_eq_getElem _ _ ht]⟩
            by_contra hge
            rcases eq_or_lt_of_le (show r ≤ t by omega) with rfl | hlt
            · omega
            · have := List.pairwise_iff_getElem.mp hltP r t hrP ht hlt; omega
          · rintro ⟨t, ht, rfl⟩
            rw [Finset.mem_range] at ht
            have ht' : t < (P.sort (· ≤ ·)).length := by omega
            rw [List.getD_eq_getElem _ _ ht']
            exact ⟨(Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem ht'),
              List.pairwise_iff_getElem.mp hltP t r ht' hrP ht⟩
        have hinj : Set.InjOn (fun t => (P.sort (· ≤ ·)).getD t 0) (Finset.range r) := by
          intro a ha b hb hab
          simp only [Finset.mem_coe, Finset.mem_range] at ha hb
          dsimp only at hab
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hab
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact ne_of_lt (List.pairwise_iff_getElem.mp hltP a b (by omega) (by omega) hlt) hab
          · exact ne_of_gt (List.pairwise_iff_getElem.mp hltP b a (by omega) (by omega) hgt) hab
        rw [hsub, Finset.card_image_of_injOn hinj, Finset.card_range]
      rw [hcard_r, List.getD_eq_getElem _ _ hr]
    · rintro ⟨i, hiP, rfl⟩
      have hiI := Finset.mem_Icc.mp (hPsub hiP)
      rw [List.getD_eq_getElem _ _ (by rw [tailOf_length]; omega), tailOf_getElem m P V (by omega)]
      simp only [show i - 1 + 1 = i by omega, hiP, ↓reduceIte]
      have hr : (P.filter (· < i)).card < (V.sort (· ≤ ·)).length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card hiP
      rw [List.getD_eq_getElem _ _ hr]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr)
  have hVeq : V1 = V2 := by
    rw [hV_eq P1 V1 h1.1, hV_eq P1 V2 h2.1, htail_eq]
  exact Prod.ext rfl hVeq

-- 6-class pigeonhole: no decreasing chain of length >= 6 in edges m P V
lemma no_decChain_len_six {m k : ℕ} (hk : 6 ≤ k) {P V : Finset ℕ} (hpv : (P, V) ∈ validPairs m) :
    (chainCounts (edges m P V) (k - 1)).sum = 0 := by
  let tail := tailOf m P V
  let arrows := edges m P V
  have hPsub := ((mem_validPairs m P V).mp hpv).1
  have hVsub := ((mem_validPairs m P V).mp hpv).2.1
  have hcard := ((mem_validPairs m P V).mp hpv).2.2.1
  have hperm := tailOf_perm hpv
  have hlen : tail.length = m := tailOf_length m P V
  have hlenV : (V.sort (· ≤ ·)).length = V.card := Finset.length_sort (r := (· ≤ ·))
  have hlenL : ((Finset.Icc 1 m \ V).sort (· ≤ ·)).length = m - V.card := by
    rw [Finset.length_sort, Finset.card_sdiff_of_subset hVsub]; simp [Nat.card_Icc]
  have hltV := finset_sort_pairwise_lt V
  have hltL := finset_sort_pairwise_lt (Finset.Icc 1 m \ V)
  have htail_mem_V : ∀ i (hi : i < m), tail[i]'(by rw [hlen]; exact hi) ∈ V ↔ i + 1 ∈ P := by
    intro i hi
    rw [tailOf_getElem m P V hi]
    dsimp only
    by_cases hiP : i + 1 ∈ P
    · simp only [hiP, ↓reduceIte, iff_true]
      have hr : (P.filter (· < i + 1)).card < (V.sort (· ≤ ·)).length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card hiP
      rw [List.getD_eq_getElem _ _ hr]
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hr)
    · simp only [hiP, ↓reduceIte, iff_false]
      have hq : i + 1 - 1 - (P.filter (· < i + 1)).card < ((Finset.Icc 1 m \ V).sort (· ≤ ·)).length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hPsub (by omega) (by omega) hiP
      rw [List.getD_eq_getElem _ _ hq]
      exact (Finset.mem_sdiff.mp ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hq))).2
  have htail_mono : ∀ i j (hi : i < m) (hj : j < m), i < j →
      (tail[i]'(by rw [hlen]; exact hi) ∈ V ↔ tail[j]'(by rw [hlen]; exact hj) ∈ V) →
      tail[i]'(by rw [hlen]; exact hi) < tail[j]'(by rw [hlen]; exact hj) := by
    intro i j hi hj hij hiff
    rw [htail_mem_V i hi, htail_mem_V j hj] at hiff
    rw [tailOf_getElem m P V hi, tailOf_getElem m P V hj]
    dsimp only
    by_cases hiP : i + 1 ∈ P
    · have hjP := hiff.mp hiP
      simp only [hiP, hjP, ↓reduceIte]
      have hr1 : (P.filter (· < i + 1)).card < (V.sort (· ≤ ·)).length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card hiP
      have hr2 : (P.filter (· < j + 1)).card < (V.sort (· ≤ ·)).length := by
        rw [hlenV, ← hcard]; exact card_filter_lt_lt_card hjP
      rw [List.getD_eq_getElem _ _ hr1, List.getD_eq_getElem _ _ hr2]
      exact List.pairwise_iff_getElem.mp hltV _ _ hr1 hr2 (card_filter_lt_strictMono hiP (by omega))
    · have hjP : j + 1 ∉ P := fun h => hiP (hiff.mpr h)
      simp only [hiP, hjP, ↓reduceIte]
      have hq1 : i + 1 - 1 - (P.filter (· < i + 1)).card < ((Finset.Icc 1 m \ V).sort (· ≤ ·)).length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hPsub (by omega) (by omega) hiP
      have hq2 : j + 1 - 1 - (P.filter (· < j + 1)).card < ((Finset.Icc 1 m \ V).sort (· ≤ ·)).length := by
        rw [hlenL, ← hcard]; exact card_compl_lt_bound hPsub (by omega) (by omega) hjP
      rw [List.getD_eq_getElem _ _ hq1, List.getD_eq_getElem _ _ hq2]
      exact List.pairwise_iff_getElem.mp hltL _ _ hq1 hq2 (card_compl_lt_strictMono hPsub (by omega) hiP (by omega))
  by_contra hne0
  have hex : ∃ ch : List (ℕ × ℕ), ch.length = k ∧ IsDecChain arrows ch := by
    have hnot : ¬ (chainCounts arrows (k - 1)).sum = 0 := hne0
    rw [List.sum_eq_zero_iff] at hnot
    push Not at hnot
    rcases hnot with ⟨x, hx, hx0⟩
    rw [List.mem_iff_getElem] at hx
    rcases hx with ⟨j, hj, rfl⟩
    rw [chainCounts_length] at hj
    rcases (chainCounts_pos_iff arrows (k - 1) j hj).mp (by omega) with ⟨ch, hlen_ch, hdec_ch, _⟩
    exact ⟨ch, by omega, hdec_ch⟩
  rcases hex with ⟨ch, hlen_ch, hmem_ch, hpw_ch⟩
  let cls : ℕ × ℕ → Fin 6 := fun e =>
    if e.1 = 0 then ⟨0, by omega⟩
    else if e.2 = 0 then ⟨5, by omega⟩
    else if e.1 ∈ V then
      if e.2 ∈ V then ⟨1, by omega⟩ else ⟨2, by omega⟩
    else
      if e.2 ∈ V then ⟨3, by omega⟩ else ⟨4, by omega⟩
  have hcls_nodup : (ch.map cls).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply hpw_ch.imp_of_mem
    intro f e hf he ⟨h1, h2⟩ hcls_eq
    have hmem_f : f ∈ edges m P V := hmem_ch f hf
    have hmem_e : e ∈ edges m P V := hmem_ch e he
    rw [edges_eq_tailOf, List.mem_iff_getElem] at hmem_f hmem_e
    rcases hmem_f with ⟨if_, hif, hfeq⟩
    rcases hmem_e with ⟨ie, hie, heeq⟩
    simp only [List.length_zip, List.length_cons, List.length_append, tailOf_length] at hif hie
    simp only [List.getElem_zip] at hfeq heeq
    by_cases hf1 : f.1 = 0
    · have he1 : e.1 = 0 := by
        simp only [cls, hf1, ↓reduceIte] at hcls_eq
        split_ifs at hcls_eq <;> simp at hcls_eq
        assumption
      omega
    · have he1 : e.1 ≠ 0 := by omega
      by_cases hf2 : f.2 = 0
      · omega
      · by_cases he2 : e.2 = 0
        · simp only [cls, hf1, he1, hf2, he2, ↓reduceIte] at hcls_eq
          split_ifs at hcls_eq <;> simp at hcls_eq
        · have hif_pos : 1 ≤ if_ := by
            by_contra h0
            have : if_ = 0 := by omega
            subst this; simp at hfeq; rw [← hfeq] at hf1; exact hf1 rfl
          have hie_pos : 1 ≤ ie := by
            by_contra h0
            have : ie = 0 := by omega
            subst this; simp at heeq; rw [← heeq] at he1; exact he1 rfl
          have hif_lt : if_ < m := by
            by_contra hge
            have hif_eq : if_ = m := by omega
            have h0 : (tail ++ [0])[m]'(by simp [hlen]) = 0 := by
              rw [List.getElem_append_right (by omega)]; simp [hlen]
            rw [← hfeq] at hf2; simp only [hif_eq] at hf2; exact hf2 h0
          have hie_lt : ie < m := by
            by_contra hge
            have hie_eq : ie = m := by omega
            have h0 : (tail ++ [0])[m]'(by simp [hlen]) = 0 := by
              rw [List.getElem_append_right (by omega)]; simp [hlen]
            rw [← heeq] at he2; simp only [hie_eq] at he2; exact he2 h0
          let a := if_ - 1
          let b := ie - 1
          have hf_eq : f = (tail[a]'(by rw [hlen]; omega), tail[a + 1]'(by rw [hlen]; omega)) := by
            rw [← hfeq]
            apply Prod.ext
            · cases if_ with | zero => omega | succ k => simp [a, tail]
            · rw [List.getElem_append_left (by rw [tailOf_length]; omega)]
              have ha1 : if_ = a + 1 := by omega
              simp [tail, ha1]
          have he_eq : e = (tail[b]'(by rw [hlen]; omega), tail[b + 1]'(by rw [hlen]; omega)) := by
            rw [← heeq]
            apply Prod.ext
            · cases ie with | zero => omega | succ k => simp [b, tail]
            · rw [List.getElem_append_left (by rw [tailOf_length]; omega)]
              have hb1 : ie = b + 1 := by omega
              simp [tail, hb1]
          have hV1 : f.1 ∈ V ↔ e.1 ∈ V := by
            simp only [cls, hf1, he1, hf2, he2, ↓reduceIte] at hcls_eq
            by_cases h1V : f.1 ∈ V <;> by_cases h2V : e.1 ∈ V <;>
              by_cases h3V : f.2 ∈ V <;> by_cases h4V : e.2 ∈ V <;>
              simp [h1V, h2V, h3V, h4V] at hcls_eq ⊢
          have hV2 : f.2 ∈ V ↔ e.2 ∈ V := by
            simp only [cls, hf1, he1, hf2, he2, ↓reduceIte] at hcls_eq
            by_cases h1V : f.1 ∈ V <;> by_cases h2V : e.1 ∈ V <;>
              by_cases h3V : f.2 ∈ V <;> by_cases h4V : e.2 ∈ V <;>
              simp [h1V, h2V, h3V, h4V] at hcls_eq ⊢
          rw [hf_eq, he_eq] at h1 h2 hV1 hV2
          dsimp only at h1 h2 hV1 hV2
          have hab : a < b := by
            by_contra hge
            rcases eq_or_lt_of_le (show b ≤ a by omega) with hba | hba
            · simp [hba] at h1
            · have := htail_mono b a (by omega) (by omega) hba hV1.symm; omega
          have := htail_mono (a + 1) (b + 1) (by omega) (by omega) (by omega) hV2
          omega
  have hle6 : (ch.map cls).length ≤ 6 := by
    have h1 := Finset.card_le_univ (ch.map cls).toFinset
    rw [List.toFinset_card_of_nodup hcls_nodup, Fintype.card_fin] at h1
    exact h1
  have hcard6 : (ch.map cls).toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup hcls_nodup, List.length_map, hlen_ch, Fintype.card_fin]
    rw [List.length_map, hlen_ch] at hle6
    omega
  have h0_mem : (⟨0, by omega⟩ : Fin 6) ∈ ch.map cls := by
    rw [← List.mem_toFinset, hcard6]; exact Finset.mem_univ _
  rw [List.mem_map] at h0_mem
  rcases h0_mem with ⟨e0, he0_ch, he0_cls⟩
  have he0_fst : e0.1 = 0 := by
    simp only [cls] at he0_cls
    split_ifs at he0_cls <;> simp at he0_cls
    assumption
  have hm_pos : 0 < m := by
    have hnd_ch : ch.Nodup := hpw_ch.imp (fun {a b} h (heq : a = b) => ne_of_lt h.1 (congrArg Prod.fst heq))
    have hsub : ch.toFinset ⊆ arrows.toFinset := by
      intro x hx; rw [List.mem_toFinset] at hx ⊢; exact hmem_ch x hx
    have hle := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hnd_ch] at hle
    have hle2 := List.toFinset_card_le arrows
    have hlen_a : arrows.length = m + 1 := by simp [arrows, edges_eq_tailOf, tailOf_length]
    omega
  have he0_snd : e0.2 = tail[0]'(by rw [hlen]; exact hm_pos) := by
    have hmem0 : e0 ∈ edges m P V := hmem_ch e0 he0_ch
    rw [edges_eq_tailOf, List.mem_iff_getElem] at hmem0
    rcases hmem0 with ⟨idx, hidx, hidx_eq⟩
    simp only [List.length_zip, List.length_cons, List.length_append, tailOf_length] at hidx
    simp only [List.getElem_zip] at hidx_eq
    have hidx0 : idx = 0 := by
      cases idx with
      | zero => rfl
      | succ j =>
        exfalso
        have ht0 : tail[j]'(by rw [hlen]; omega) = 0 := by
          have := congrArg Prod.fst hidx_eq
          simpa [he0_fst, tail] using this
        have h0_mem_t : 0 ∈ tail := by rw [← ht0]; exact List.getElem_mem _
        rw [hperm.mem_iff, List.mem_range'_1] at h0_mem_t; omega
    subst hidx0
    have := congrArg Prod.snd hidx_eq
    simpa [List.getElem_append_left (by rw [tailOf_length m P V]; exact hm_pos), tail] using this.symm
  have hlt_e0 : ∀ e ∈ ch, e.1 ≠ 0 → e.2 < tail[0]'(by rw [hlen]; exact hm_pos) := by
    intro e he he1
    rw [List.mem_iff_getElem] at he0_ch he
    rcases he0_ch with ⟨i0, hi0, rfl⟩
    rcases he with ⟨i1, hi1, rfl⟩
    have hne : i0 ≠ i1 := by intro h; subst h; exact he1 he0_fst
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := List.pairwise_iff_getElem.mp hpw_ch i0 i1 hi0 hi1 hlt
      rw [← he0_snd]; exact this.2
    · have := List.pairwise_iff_getElem.mp hpw_ch i1 i0 hi1 hi0 hgt
      omega
  by_cases ht0V : tail[0]'(by rw [hlen]; exact hm_pos) ∈ V
  · have h1_mem : (⟨1, by omega⟩ : Fin 6) ∈ ch.map cls := by
      rw [← List.mem_toFinset, hcard6]; exact Finset.mem_univ _
    rw [List.mem_map] at h1_mem
    rcases h1_mem with ⟨e1, he1_ch, he1_cls⟩
    have he1_props : e1.1 ≠ 0 ∧ e1.2 ≠ 0 ∧ e1.2 ∈ V := by
      simp only [cls] at he1_cls
      split_ifs at he1_cls <;> simp at he1_cls
      exact ⟨‹_›, ‹_›, ‹_›⟩
    have hlt := hlt_e0 e1 he1_ch he1_props.1
    have he1_tail : e1.2 ∈ tail := by
      rw [hperm.mem_iff, List.mem_range'_1]
      have := Finset.mem_Icc.mp (hVsub he1_props.2.2)
      omega
    rw [List.mem_iff_getElem] at he1_tail
    rcases he1_tail with ⟨idx, hidx, hidx_eq⟩
    rw [hlen] at hidx
    cases idx with
    | zero => omega
    | succ j =>
      have := htail_mono 0 (j + 1) hm_pos hidx (by omega) (by rw [hidx_eq]; exact ⟨fun _ => he1_props.2.2, fun _ => ht0V⟩)
      omega
  · have h4_mem : (⟨4, by omega⟩ : Fin 6) ∈ ch.map cls := by
      rw [← List.mem_toFinset, hcard6]; exact Finset.mem_univ _
    rw [List.mem_map] at h4_mem
    rcases h4_mem with ⟨e4, he4_ch, he4_cls⟩
    have he4_props : e4.1 ≠ 0 ∧ e4.2 ≠ 0 ∧ e4.2 ∉ V := by
      simp only [cls] at he4_cls
      split_ifs at he4_cls <;> simp at he4_cls
      exact ⟨‹_›, ‹_›, ‹_›⟩
    have hlt := hlt_e0 e4 he4_ch he4_props.1
    have he4_tail : e4.2 ∈ tail := by
      have hmem4 : e4 ∈ (0 :: tail).zip (tail ++ [0]) := hmem_ch e4 he4_ch
      have h2 := (List.of_mem_zip hmem4).2
      simp only [List.mem_append, List.mem_singleton] at h2
      exact h2.resolve_right he4_props.2.1
    rw [List.mem_iff_getElem] at he4_tail
    rcases he4_tail with ⟨idx, hidx, hidx_eq⟩
    rw [hlen] at hidx
    cases idx with
    | zero => omega
    | succ j =>
      have := htail_mono 0 (j + 1) hm_pos hidx (by omega) (by rw [hidx_eq]; exact ⟨fun h => absurd h ht0V, fun h => absurd h he4_props.2.2⟩)
      omega

theorem main_1556 : wishpool_target_prop := by
  intro n k hn hk
  by_cases hk2 : k ≤ 2
  · simp only [hk2, ↓reduceIte]
    have hk_cases : k = 1 ∨ k = 2 := by omega
    rcases hk_cases with rfl | rfl
    · simp [avoiders_k_eq_one hn]
    · by_cases hn1 : n = 1
      · subst hn1; simpa using avoiders_one_two
      · simp [hn1, avoiders_ge_two_two (by omega : 2 ≤ n)]
  · simp only [hk2, ↓reduceIte]
    by_cases hk6 : 6 ≤ k
    · simp only [hk6, ↓reduceIte]
      rw [avoiders_ncard_eq_subsetSum hn hk, subsetSum_eq_card_validPairs_filter]
      have hfilt : (validPairs (n - 1)).filter (fun pv => (chainCounts (edges (n - 1) pv.1 pv.2) (k - 1)).sum = 0) =
          validPairs (n - 1) :=
        Finset.filter_true_of_mem fun pv hpv => no_decChain_len_six hk6 hpv
      rw [hfilt, card_validPairs]
    · simp only [hk6, ↓reduceIte]
      exact avoiders_ncard_eq_subsetSum hn hk

theorem wishpool_solution : wishpool_target_prop := main_1556
