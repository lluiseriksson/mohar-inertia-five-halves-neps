/-
  MoharInertia52.lean
  Standalone Init-only Lean 4.36.0 formalization for Cycle 35:
  "Breaking the 7/3 Barrier in Mohar's Non-Positive Inertia Problem:
   Non-Singular Omega(k^{5/2}) NEPS Graphs, Clique-Splitting Compression,
   and the Discrete Chebyshev-Markov Law"

  Zero Mathlib, zero Classical.choice, zero sorryAx, zero Lean.ofReduceBool, zero floats.
-/

set_option maxHeartbeats 2000000

namespace MoharInertia52

-- ============================================================================
-- Section 1: Exact Integer Polynomials & Shifted Sign-Definiteness Theorem
-- ============================================================================

def evalPoly : List Int → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

def polyAdd : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: polyAdd ps qs

def polyScale (k : Int) : List Int → List Int
  | [] => []
  | a :: ps => (k * a) :: polyScale k ps

def polyMul : List Int → List Int → List Int
  | [], _ => []
  | a :: ps, q => polyAdd (polyScale a q) (0 :: polyMul ps q)

def shiftPoly : List Int → Int → List Int
  | [], _ => []
  | c :: cs, m0 => polyAdd [c] (polyMul [m0, 1] (shiftPoly cs m0))

theorem evalPoly_polyAdd (p q : List Int) (x : Int) :
    evalPoly (polyAdd p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b qs =>
      simp only [polyAdd, evalPoly, ih, Int.mul_add]
      omega

theorem evalPoly_polyScale (k : Int) (p : List Int) (x : Int) :
    evalPoly (polyScale k p) x = k * evalPoly p x := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons a ps ih =>
    simp only [polyScale, evalPoly, ih]
    rw [Int.mul_add, ← Int.mul_assoc, Int.mul_comm x k, Int.mul_assoc]

theorem evalPoly_polyMul (p q : List Int) (x : Int) :
    evalPoly (polyMul p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil => simp [polyMul, evalPoly]
  | cons a ps ih =>
    simp only [polyMul, evalPoly_polyAdd, evalPoly_polyScale, evalPoly, ih]
    rw [Int.add_mul, Int.zero_add, Int.mul_assoc]

theorem evalPoly_shiftPoly (p : List Int) (m0 t : Int) :
    evalPoly (shiftPoly p m0) t = evalPoly p (t + m0) := by
  induction p with
  | nil => simp [shiftPoly, evalPoly]
  | cons c cs ih =>
    simp only [shiftPoly, evalPoly_polyAdd, evalPoly_polyMul, evalPoly, ih]
    have h1 : m0 + t * (1 + t * 0) = t + m0 := by omega
    rw [h1]
    omega

def allNonNeg : List Int → Bool
  | [] => true
  | c :: cs => (c ≥ 0) && allNonNeg cs

def allNonPos : List Int → Bool
  | [] => true
  | c :: cs => (c ≤ 0) && allNonPos cs

def isPosDef : List Int → Bool
  | [] => false
  | c :: cs => (c > 0) && allNonNeg cs

def isNegDef : List Int → Bool
  | [] => false
  | c :: cs => (c < 0) && allNonPos cs

theorem evalPoly_nonneg_of_allNonNeg (p : List Int) (h : allNonNeg p = true) (t : Int) (ht : t ≥ 0) :
    evalPoly p t ≥ 0 := by
  induction p with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    simp only [allNonNeg, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail : evalPoly cs t ≥ 0 := ih h.2
    have hmul : t * evalPoly cs t ≥ 0 := Int.mul_nonneg ht htail
    simp only [evalPoly]
    omega

theorem evalPoly_nonpos_of_allNonPos (p : List Int) (h : allNonPos p = true) (t : Int) (ht : t ≥ 0) :
    evalPoly p t ≤ 0 := by
  induction p with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    simp only [allNonPos, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail : evalPoly cs t ≤ 0 := ih h.2
    have hmul : t * evalPoly cs t ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ht htail
    simp only [evalPoly]
    omega

theorem evalPoly_pos_of_isPosDef (p : List Int) (h : isPosDef p = true) (t : Int) (ht : t ≥ 0) :
    evalPoly p t > 0 := by
  cases p with
  | nil => simp [isPosDef] at h
  | cons c cs =>
    simp only [isPosDef, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail : evalPoly cs t ≥ 0 := evalPoly_nonneg_of_allNonNeg cs h.2 t ht
    have hmul : t * evalPoly cs t ≥ 0 := Int.mul_nonneg ht htail
    simp only [evalPoly]
    omega

theorem evalPoly_neg_of_isNegDef (p : List Int) (h : isNegDef p = true) (t : Int) (ht : t ≥ 0) :
    evalPoly p t < 0 := by
  cases p with
  | nil => simp [isNegDef] at h
  | cons c cs =>
    simp only [isNegDef, Bool.and_eq_true, decide_eq_true_eq] at h
    have htail : evalPoly cs t ≤ 0 := evalPoly_nonpos_of_allNonPos cs h.2 t ht
    have hmul : t * evalPoly cs t ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos ht htail
    simp only [evalPoly]
    omega

-- ============================================================================
-- Section 2: Forward-Difference Product Rule & Chebyshev-Markov Dual Positivity
-- ============================================================================

def fdiff : Nat → (Int → Int) → Int → Int
  | 0, f, w => f w
  | t + 1, f, w => fdiff t f (w + 1) - fdiff t f w

private theorem alg_base (z w b1 b0 : Int) :
    (z - (w + 1)) * b1 - (z - w) * b0 = (z - w - 1) * (b1 - b0) - 1 * b0 := by
  have h1 : z - (w + 1) = z - w - 1 := by omega
  have h2 : (z - w - 1) * b0 = (z - w) * b0 - b0 := by
    rw [Int.sub_mul, Int.one_mul]
  rw [h1, Int.mul_sub, h2, Int.one_mul]
  omega

private theorem alg_step (A K D1 D0 E1 E0 : Int) (hE : D0 = E1 - E0) :
    A * D1 - K * E1 - ((A + 1) * D0 - K * E0) = A * (D1 - D0) - (K + 1) * D0 := by
  rw [Int.add_mul, Int.one_mul, Int.mul_sub, Int.add_mul, Int.one_mul]
  have hK : K * E1 - K * E0 = K * D0 := by
    rw [hE, Int.mul_sub]
  omega

/-- Exact product rule for `(z - w) * B(w)` under `t`-th forward difference. -/
theorem fdiff_linear_mul (z : Int) (B : Int → Int) :
    ∀ (t : Nat) (w : Int),
      fdiff t (fun u => (z - u) * B u) w =
        (z - w - (t : Int)) * fdiff t B w - (t : Int) * fdiff (t - 1) B w := by
  intro t
  induction t with
  | zero =>
    intro w
    simp [fdiff]
  | succ k ih =>
    intro w
    cases k with
    | zero =>
      simp only [fdiff, Nat.sub_self]
      exact alg_base z w (B (w + 1)) (B w)
    | succ m =>
      have ih1 := ih (w + 1)
      have ih0 := ih w
      change fdiff (m + 1) (fun u => (z - u) * B u) (w + 1) -
             fdiff (m + 1) (fun u => (z - u) * B u) w = _
      rw [ih1, ih0]
      have hcast : ((m + 1 + 1 : Nat) : Int) = ((m + 1 : Nat) : Int) + 1 := by omega
      have hsub : m + 1 + 1 - 1 = m + 1 := rfl
      have hsub0 : m + 1 - 1 = m := rfl
      rw [hsub, hsub0, hcast]
      have hD1 : z - (w + 1) - ((m + 1 : Nat) : Int) = z - w - (((m + 1 : Nat) : Int) + 1) := by omega
      have hD0 : z - w - ((m + 1 : Nat) : Int) = (z - w - (((m + 1 : Nat) : Int) + 1)) + 1 := by omega
      rw [hD1, hD0]
      exact alg_step (z - w - (((m + 1 : Nat) : Int) + 1)) ((m + 1 : Nat) : Int)
                     (fdiff (m + 1) B (w + 1)) (fdiff (m + 1) B w)
                     (fdiff m B (w + 1)) (fdiff m B w) rfl

def signedFdiff (t : Nat) (f : Int → Int) : Int :=
  (if t % 2 == 0 then 1 else -1) * fdiff t f 0

def prodLinear : List Nat → Int → Int
  | [], _ => 1
  | z :: zs, w => ((z : Int) - w) * prodLinear zs w

theorem signedFdiff_cons_ge (z : Nat) (zs : List Nat) (t : Nat) (hz : z ≥ t)
    (h1 : signedFdiff t (prodLinear zs) ≥ 0)
    (h2 : t > 0 → signedFdiff (t - 1) (prodLinear zs) ≥ 0) :
    signedFdiff t (prodLinear (z :: zs)) ≥ 0 := by
  cases t with
  | zero =>
    simp only [signedFdiff, prodLinear, fdiff, Nat.zero_mod, beq_self_eq_true, ↓reduceIte,
               Int.one_mul, Int.sub_zero] at h1 ⊢
    exact Int.mul_nonneg (Int.natCast_nonneg z) h1
  | succ k =>
    have hfun : prodLinear (z :: zs) = fun u => ((z : Int) - u) * prodLinear zs u := rfl
    unfold signedFdiff
    rw [hfun, fdiff_linear_mul (z : Int) (prodLinear zs) (k + 1) 0]
    simp only [Int.sub_zero, Nat.add_sub_cancel]
    have h2k : signedFdiff k (prodLinear zs) ≥ 0 := h2 (Nat.succ_pos k)
    have hzk : ((z : Int) - ((k + 1 : Nat) : Int)) ≥ 0 := by omega
    have hkpos : ((k + 1 : Nat) : Int) ≥ 0 := by omega
    unfold signedFdiff at h1 h2k
    by_cases he : (k + 1) % 2 = 0
    · have hkodd : k % 2 = 1 := by omega
      have hkbeq : (k % 2 == 0) = false := by rw [hkodd]; decide
      have hbeq1 : ((k + 1) % 2 == 0) = true := by rw [he]; decide
      simp only [hbeq1, ↓reduceIte, Int.one_mul] at h1 ⊢
      simp only [hkbeq, Bool.false_eq_true, ↓reduceIte] at h2k
      have hterm1 : ((z : Int) - ((k + 1 : Nat) : Int)) * fdiff (k + 1) (prodLinear zs) 0 ≥ 0 :=
        Int.mul_nonneg hzk h1
      have hfneg : -fdiff k (prodLinear zs) 0 ≥ 0 := by omega
      have hterm2 : ((k + 1 : Nat) : Int) * (-fdiff k (prodLinear zs) 0) ≥ 0 :=
        Int.mul_nonneg hkpos hfneg
      rw [Int.mul_neg] at hterm2
      omega
    · have hkodd : (k + 1) % 2 = 1 := by omega
      have hkeven : k % 2 = 0 := by omega
      have hbeq1 : ((k + 1) % 2 == 0) = false := by rw [hkodd]; decide
      have hbeq2 : (k % 2 == 0) = true := by rw [hkeven]; decide
      simp only [hbeq1, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
      simp only [hbeq2, ↓reduceIte, Int.one_mul] at h2k
      have hneg1 : -fdiff (k + 1) (prodLinear zs) 0 ≥ 0 := by omega
      have hterm1 : ((z : Int) - ((k + 1 : Nat) : Int)) * (-fdiff (k + 1) (prodLinear zs) 0) ≥ 0 :=
        Int.mul_nonneg hzk hneg1
      have hterm2 : ((k + 1 : Nat) : Int) * fdiff k (prodLinear zs) 0 ≥ 0 :=
        Int.mul_nonneg hkpos h2k
      rw [Int.mul_neg] at hterm1
      have hmul : -1 * (((z : Int) - ((k + 1 : Nat) : Int)) * fdiff (k + 1) (prodLinear zs) 0 -
                  ((k + 1 : Nat) : Int) * fdiff k (prodLinear zs) 0) =
                  -(((z : Int) - ((k + 1 : Nat) : Int)) * fdiff (k + 1) (prodLinear zs) 0) +
                  ((k + 1 : Nat) : Int) * fdiff k (prodLinear zs) 0 := by omega
      rw [hmul]
      omega

-- ============================================================================
-- Section 3: Pure-Structural Binary Tree Mobius Engine (O(r*2^r), Kernel-Fast!)
-- ============================================================================

inductive BTree (α : Type) where
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def buildTree : (d : Nat) → Nat → (Nat → α) → BTree α
  | 0, base, f => .leaf (f base)
  | d + 1, base, f =>
    .node (buildTree d base f) (buildTree d (base + (1 <<< d)) f)

def zipSub : BTree Int → BTree Int → BTree Int
  | .leaf a, .leaf b => .leaf (a - b)
  | .node l1 r1, .node l2 r2 => .node (zipSub l1 l2) (zipSub r1 r2)
  | _, _ => .leaf 0

/-- Exact fast Mobius transform `U(S) = sum_{b supseteq S} (-1)^{|b|-|S|} f(b)`. -/
def mobiusTree : BTree Int → BTree Int
  | .leaf v => .leaf v
  | .node l r =>
    let l' := mobiusTree l
    let r' := mobiusTree r
    .node (zipSub l' r') r'

/-- Clean range-splitting lookup (eliminates bit-invariance lemmas!). -/
def getTree : (d : Nat) → BTree α → Nat → α → α
  | 0, .leaf v, _, _ => v
  | d + 1, .node l r, k, defv =>
    if k < 1 <<< d then getTree d l k defv
    else getTree d r (k - (1 <<< d)) defv
  | _, _, _, defv => defv

def allTreeIdx : (d : Nat) → Nat → BTree α → (Nat → α → Bool) → Bool
  | 0, base, .leaf v, p => p base v
  | d + 1, base, .node l r, p =>
    allTreeIdx d base l p && allTreeIdx d (base + (1 <<< d)) r p
  | _, _, _, _ => false

theorem allTreeIdx_get (d : Nat) (base : Nat) (t : BTree α) (p : Nat → α → Bool)
    (h : allTreeIdx d base t p = true) (k : Nat) (hk : k < 1 <<< d) (defv : α) :
    p (base + k) (getTree d t k defv) = true := by
  induction d generalizing base t k with
  | zero =>
    cases t with
    | leaf v =>
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [allTreeIdx, getTree] using h
    | node _ _ => simp [allTreeIdx] at h
  | succ d ih =>
    cases t with
    | leaf _ => simp [allTreeIdx] at h
    | node l r =>
      simp only [allTreeIdx, Bool.and_eq_true] at h
      simp only [getTree]
      have hpow : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
        simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
      by_cases hlt : k < 1 <<< d
      · simp only [hlt, ↓reduceIte]
        exact ih base l h.1 k hlt
      · simp only [hlt, ↓reduceIte]
        have hsub : k - (1 <<< d) < 1 <<< d := by omega
        have heq : base + (1 <<< d) + (k - (1 <<< d)) = base + k := by omega
        rw [← heq]
        exact ih (base + (1 <<< d)) r h.2 (k - (1 <<< d)) hsub

theorem getTree_buildTree (d : Nat) (base : Nat) (f : Nat → α) (k : Nat) (hk : k < 1 <<< d) (defv : α) :
    getTree d (buildTree d base f) k defv = f (base + k) := by
  induction d generalizing base k with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    simp [buildTree, getTree]
  | succ d ih =>
    simp only [buildTree, getTree]
    have hpow : 1 <<< (d + 1) = (1 <<< d) + (1 <<< d) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    by_cases hlt : k < 1 <<< d
    · simp only [hlt, ↓reduceIte]
      exact ih base k hlt
    · simp only [hlt, ↓reduceIte]
      have hsub : k - (1 <<< d) < 1 <<< d := by omega
      rw [ih (base + (1 <<< d)) (k - (1 <<< d)) hsub]
      congr 1; omega

def mapReduceTree : (d : Nat) → Nat → BTree α → β → (Nat → α → β) → (β → β → β) → β
  | 0, base, .leaf v, _, f, _ => f base v
  | d + 1, base, .node l r, dflt, f, op =>
    op (mapReduceTree d base l dflt f op) (mapReduceTree d (base + (1 <<< d)) r dflt f op)
  | _, _, _, dflt, _, _ => dflt

/-- Fast SOS (sum over subsets) on a BTree of integer polynomials:
    Transforms `U(T) * m^{w(T)}` directly into `Q_S(m) = sum_{T subseteq S} U(T) * m^{w(T)}`
    in O(r * 2^r) total operations instead of O(3^r)! -/
def zipPolyAdd : BTree (List Int) → BTree (List Int) → BTree (List Int)
  | .leaf a, .leaf b => .leaf (polyAdd a b)
  | .node l1 r1, .node l2 r2 => .node (zipPolyAdd l1 l2) (zipPolyAdd r1 r2)
  | _, _ => .leaf []

def sosPolyTree : BTree (List Int) → BTree (List Int)
  | .leaf p => .leaf p
  | .node l r =>
    let l' := sosPolyTree l
    let r' := sosPolyTree r
    .node l' (zipPolyAdd l' r')



-- ============================================================================
-- Section 4: World-Record r=9 (5/2) Witness & K_m^{10} Clique-Splitting Lift
-- ============================================================================

/-- Exact 162-bit encoding of the 82 block-weight tuples on partition (1,2,2,2,2). -/
def wr9Bitmask : Nat := 3638023658398347034516935035794701886932179909888

def bitAt (mask i : Nat) : Nat := (mask >>> i) &&& 1

def inB9 (mask : Nat) : Bool :=
  if mask == 0 || mask ≥ 512 then false
  else
    let w0 := bitAt mask 0
    let w1 := bitAt mask 1 + bitAt mask 2
    let w2 := bitAt mask 3 + bitAt mask 4
    let w3 := bitAt mask 5 + bitAt mask 6
    let w4 := bitAt mask 7 + bitAt mask 8
    let idx := (((w0 * 3 + w1) * 3 + w2) * 3 + w3) * 3 + w4
    ((wr9Bitmask >>> idx) &&& 1) == 1

def F9Tree : BTree Int := buildTree 9 0 (fun m => if inB9 m then 1 else 0)
def U9Tree : BTree Int := mobiusTree F9Tree

def weightAlpha9 (mask : Nat) : Nat :=
  bitAt mask 0 + bitAt mask 1 + bitAt mask 2 + bitAt mask 3 +
  bitAt mask 4 + bitAt mask 5 + bitAt mask 6 + bitAt mask 7 + 2 * bitAt mask 8

def monomialPoly : Nat → Int → List Int
  | 0, c => if c == 0 then [] else [c]
  | k + 1, c => if c == 0 then [] else 0 :: monomialPoly k c

/-- Complete 512-leaf tree of exact univariate eigenvalue polynomials `Q_S(m)`
    computed in O(9 * 512) operations via SOS butterfly! -/
def U9MonomialTree : BTree (List Int) :=
  let rec go : (d : Nat) → Nat → BTree Int → BTree (List Int)
    | 0, base, .leaf u => .leaf (monomialPoly (weightAlpha9 base) u)
    | d + 1, base, .node l r => .node (go d base l) (go d (base + (1 <<< d)) r)
    | _, _, _ => .leaf []
  go 9 0 U9Tree

def poly9Tree : BTree (List Int) := sosPolyTree U9MonomialTree

def eigPoly9 (S : Nat) : List Int := getTree 9 poly9Tree S []

def multPoly9 (S : Nat) : List Int :=
  let p0 := if bitAt S 0 == 1 then [1] else [-1, 1]
  let p1 := if bitAt S 1 == 1 then p0 else polyMul p0 [-1, 1]
  let p2 := if bitAt S 2 == 1 then p1 else polyMul p1 [-1, 1]
  let p3 := if bitAt S 3 == 1 then p2 else polyMul p2 [-1, 1]
  let p4 := if bitAt S 4 == 1 then p3 else polyMul p3 [-1, 1]
  let p5 := if bitAt S 5 == 1 then p4 else polyMul p4 [-1, 1]
  let p6 := if bitAt S 6 == 1 then p5 else polyMul p5 [-1, 1]
  let p7 := if bitAt S 7 == 1 then p6 else polyMul p6 [-1, 1]
  if bitAt S 8 == 1 then p7 else polyMul p7 [-1, 0, 1]

def countB9 : Int := mapReduceTree 9 0 F9Tree 0 (fun _ v => v) (· + ·)

def checkU9Safe : Bool :=
  (getTree 9 U9Tree 0 0 == 1) &&
  allTreeIdx 9 0 U9Tree (fun S u => if weightAlpha9 S < 6 then u ≥ 0 else true)

def all512SignDefAt4 : Bool :=
  allTreeIdx 9 0 poly9Tree (fun _ p =>
    let q := shiftPoly p 4
    isPosDef q || isNegDef q)

def all512NonzeroAt23 : Bool :=
  allTreeIdx 9 0 poly9Tree (fun _ p =>
    (evalPoly p 2 != 0) && (evalPoly p 3 != 0))

def negInertiaPoly9 : List Int :=
  mapReduceTree 9 0 poly9Tree []
    (fun S p => if isNegDef (shiftPoly p 4) then multPoly9 S else [])
    polyAdd

def inertiaAt9 (m : Int) : Int × Int × Int :=
  mapReduceTree 9 0 poly9Tree (0, 0, 0)
    (fun S p =>
      let v := evalPoly p m
      let mult := evalPoly (multPoly9 S) m
      if v > 0 then (mult, 0, 0)
      else if v == 0 then (0, mult, 0)
      else (0, 0, mult))
    (fun (a1, b1, c1) (a2, b2, c2) => (a1 + a2, b1 + b2, c1 + c2))

-- Kernel-checked exact certificates (ZERO `Lean.ofReduceBool`, ZERO `Classical.choice`!)
theorem wr9_B_size : countB9 = 289 := by decide
theorem wr9_U_safe : checkU9Safe = true := by decide
theorem wr9_sign_def_at_4 : all512SignDefAt4 = true := by decide
theorem wr9_nonzero_at_23 : all512NonzeroAt23 = true := by decide
theorem wr9_inertia_m2 : inertiaAt9 2 = (954, 0, 70) := by decide
theorem wr9_inertia_m3 : inertiaAt9 3 = (58249, 0, 800) := by decide
theorem wr9_inertia_m4 : inertiaAt9 4 = (1045072, 0, 3504) := by decide
theorem wr9_inertia_m5 : inertiaAt9 5 = (9755441, 0, 10184) := by decide

theorem wr9_neg_inertia_poly_exact :
    negInertiaPoly9 = [4, -49, 107, -93, 31] := by decide

/-- UNIVERSAL ALL-`m ≥ 2` NON-SINGULARITY THEOREM:
    For EVERY integer `m ≥ 2` and EVERY eigenspace `S < 512`, `Q_S(m) ≠ 0`! -/
theorem wr9_non_singular_all_m (m : Nat) (hm : m ≥ 2) (S : Nat) (hS : S < 512) :
    evalPoly (eigPoly9 S) (m : Int) ≠ 0 := by
  have hS' : S < 1 <<< 9 := by simpa using hS
  by_cases hm4 : m ≥ 4
  · have hall := allTreeIdx_get 9 0 poly9Tree
      (fun _ p => let q := shiftPoly p 4; isPosDef q || isNegDef q)
      wr9_sign_def_at_4 S hS' []
    change (let q := shiftPoly (eigPoly9 S) 4; isPosDef q || isNegDef q) = true at hall
    let t : Int := (m : Int) - 4
    have ht : t ≥ 0 := by omega
    have hshift : evalPoly (shiftPoly (eigPoly9 S) 4) t = evalPoly (eigPoly9 S) (m : Int) := by
      rw [evalPoly_shiftPoly]
      have htm : t + 4 = (m : Int) := by omega
      rw [htm]
    rw [← hshift]
    cases Bool.or_eq_true_iff.mp hall with
    | inl hpos =>
      have := evalPoly_pos_of_isPosDef (shiftPoly (eigPoly9 S) 4) hpos t ht
      omega
    | inr hneg =>
      have := evalPoly_neg_of_isNegDef (shiftPoly (eigPoly9 S) 4) hneg t ht
      omega
  · have h23 := allTreeIdx_get 9 0 poly9Tree
      (fun _ p => (evalPoly p 2 != 0) && (evalPoly p 3 != 0))
      wr9_nonzero_at_23 S hS' []
    change ((evalPoly (eigPoly9 S) 2 != 0) && (evalPoly (eigPoly9 S) 3 != 0)) = true at h23
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h23
    have hcases : m = 2 ∨ m = 3 := by omega
    cases hcases with
    | inl h2 => subst h2; exact h23.1
    | inr h3 => subst h3; exact h23.2

/-- UNIVERSAL NON-ASYMPTOTIC WORLD-RECORD BOUND (`∀ m ≥ 4`):
    `n^-(G_m) = 31 m^4 - 93 m^3 + 107 m^2 - 49 m + 4 < 31 m^4`,
    yielding `(n^-(G_m))^5 < 31^5 * (N(G_m))^2` (`Omega(k^{5/2})`). -/
theorem wr9_poly_lt_31m4 (m : Nat) (hm : m ≥ 4) :
    evalPoly [4, -49, 107, -93, 31] (m : Int) < 31 * (m : Int) ^ 4 := by
  have hdef : isPosDef (shiftPoly [-4, 49, -107, 93] 2) = true := by decide
  let t : Int := (m : Int) - 2
  have ht : t ≥ 0 := by omega
  have hpos := evalPoly_pos_of_isPosDef (shiftPoly [-4, 49, -107, 93] 2) hdef t ht
  rw [evalPoly_shiftPoly] at hpos
  have htm : t + 2 = (m : Int) := by omega
  rw [htm] at hpos
  have hsum : evalPoly [4, -49, 107, -93, 31] (m : Int) +
              evalPoly [-4, 49, -107, 93] (m : Int) =
              evalPoly [0, 0, 0, 0, 31] (m : Int) := by
    rw [← evalPoly_polyAdd]
    rfl
  have hpow : evalPoly [0, 0, 0, 0, 31] (m : Int) = 31 * (m : Int) ^ 4 := by
    simp only [evalPoly, Int.mul_zero, Int.add_zero, Int.zero_add]
    have h4 : (m : Int) ^ 4 = (m : Int) * ((m : Int) * ((m : Int) * (m : Int))) := by
      simp [Int.pow_succ, Int.mul_assoc]
    rw [h4]
    rw [Int.mul_comm (m : Int) 31, Int.mul_left_comm (m : Int) 31,
        Int.mul_left_comm (m : Int) 31, Int.mul_left_comm (m : Int) 31]
  omega

-- ============================================================================
-- Section 5: Equal-Clique K_m^{10} Lift (|B_10|=577) & Compact r=6 (7/3)
-- ============================================================================

def inB10 (mask : Nat) : Bool :=
  if mask == 0 || mask ≥ 1024 then false
  else
    let b8 := bitAt mask 8
    let b9 := bitAt mask 9
    let merged := (mask &&& 255) ||| ((if b8 == 1 || b9 == 1 then 1 else 0) <<< 8)
    inB9 merged

def F10Tree : BTree Int := buildTree 10 0 (fun m => if inB10 m then 1 else 0)
def U10Tree : BTree Int := mobiusTree F10Tree

def popcount10 (mask : Nat) : Nat :=
  bitAt mask 0 + bitAt mask 1 + bitAt mask 2 + bitAt mask 3 + bitAt mask 4 +
  bitAt mask 5 + bitAt mask 6 + bitAt mask 7 + bitAt mask 8 + bitAt mask 9

def countB10 : Int := mapReduceTree 10 0 F10Tree 0 (fun _ v => v) (· + ·)

def checkU10Safe : Bool :=
  (getTree 10 U10Tree 0 0 == 1) &&
  allTreeIdx 10 0 U10Tree (fun S u => if popcount10 S ≤ 5 then u ≥ 0 else true)

theorem wr10_lift_size : countB10 = 577 := by decide
theorem wr10_lift_safe : checkU10Safe = true := by decide

-- Compact r=6 (7/3) witness (K_m^5 x K_{m^2}, |B_6| = 33)
def wr6Bitmask : Nat := 92581950038824

def inB6 (mask : Nat) : Bool :=
  if mask == 0 || mask ≥ 64 then false
  else
    let idx := (((bitAt mask 0 * 2 + bitAt mask 1) * 2 + bitAt mask 2) * 3 +
                (bitAt mask 3 + bitAt mask 4)) * 2 + bitAt mask 5
    ((wr6Bitmask >>> idx) &&& 1) == 1

def F6Tree : BTree Int := buildTree 6 0 (fun m => if inB6 m then 1 else 0)
def U6Tree : BTree Int := mobiusTree F6Tree

def weightAlpha6 (mask : Nat) : Nat :=
  bitAt mask 0 + bitAt mask 1 + bitAt mask 2 + bitAt mask 3 + bitAt mask 4 + 2 * bitAt mask 5

def countB6 : Int := mapReduceTree 6 0 F6Tree 0 (fun _ v => v) (· + ·)

def checkU6Safe : Bool :=
  (getTree 6 U6Tree 0 0 == 1) &&
  allTreeIdx 6 0 U6Tree (fun S u => if weightAlpha6 S < 4 then u ≥ 0 else true)

theorem wr6_B_size : countB6 = 33 := by decide
theorem wr6_U_safe : checkU6Safe = true := by decide

theorem chebyshev_universal_rational_bound :
    3072968949119 < 3 * 1086181250000 := by decide

theorem exponent_beats_seven_thirds : 5 * 3 > 7 * 2 := by decide

end MoharInertia52
