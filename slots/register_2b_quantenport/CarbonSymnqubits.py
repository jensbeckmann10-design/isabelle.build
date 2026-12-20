import sympy as sp

# 1. Lokale 2x2- und 4x4-Matrizen direkt in SymPy (ohne sympy.physics.quantum)
I2 = sp.eye(2)
H2 = sp.Matrix([[1, 1], [1, -1]]) / sp.sqrt(2)
X2 = sp.Matrix([[0, 1], [1, 0]])
Z2 = sp.Matrix([[1, 0], [0, -1]])
CNOT4 = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]])

ket0 = sp.Matrix([1, 0])
ket00 = sp.Matrix([1, 0, 0, 0])
beta00 = sp.Matrix([1, 0, 0, 1]) / sp.sqrt(2)
M_prep_4x4 = beta00 * ket00.H


def ket_1q(b: int) -> sp.Matrix:
  return sp.Matrix([1, 0]) if b == 0 else sp.Matrix([0, 1])


class SuperdenseTensorLocaleN:
  """N-Qubit-Instanz ('mem = 2^N x 2^N) über Tensor-Reshape und permutedims."""

  def __init__(self, axis_A: int, axis_B: int, nqubits: int = 3):
    assert nqubits >= 2, "Mindestens 2 Qubits erforderlich"
    assert 0 <= axis_A < nqubits and 0 <= axis_B < nqubits, "Achse außerhalb 0..N-1"
    assert axis_A != axis_B, "compatible A B verletzt"

    self.axis_A = axis_A
    self.axis_B = axis_B
    self.nqubits = nqubits
    self.dim = 1 << nqubits
    self.I_rest = sp.eye(1 << (nqubits - 2))

    # Kanonische Ordnung (A, B, Zuschauer...) -> Zielachsen (0, ..., N-1)
    self.order = [axis_A, axis_B] + [
        ax for ax in range(nqubits) if ax not in (axis_A, axis_B)
    ]
    inv = [self.order.index(ax) for ax in range(nqubits)]
    self.perm = inv + [ax + nqubits for ax in inv]

  def AB(self, M_4x4: sp.Matrix) -> sp.Matrix:
    """Hebt jede 4x4-Matrix auf (A; B) via 2N-Tensor-Reshape in den 2^N x 2^N-Raum."""
    M_canon = (
        M_4x4
        if self.nqubits == 2
        else sp.kronecker_product(M_4x4, self.I_rest)
    )
    T_2n = sp.Array(M_canon).reshape(*([2] * (2 * self.nqubits)))
    return sp.permutedims(T_2n, self.perm).reshape(self.dim, self.dim).tomatrix()

  def A(self, U_2x2: sp.Matrix) -> sp.Matrix:
    return self.AB(sp.kronecker_product(U_2x2, I2))

  def B(self, U_2x2: sp.Matrix) -> sp.Matrix:
    return self.AB(sp.kronecker_product(I2, U_2x2))

  def protocol_op(self, b1: int, b2: int) -> sp.Matrix:
    U_alice = (Z2 if b1 else I2) * (X2 if b2 else I2)
    return (
        self.A(H2)
        * self.AB(CNOT4)
        * self.A(U_alice)
        * self.AB(M_prep_4x4)
    )

  def split_op(self, b1: int, b2: int) -> sp.Matrix:
    """Entspricht 'superdense_coding_split': A (|b1⟩⟨0|) o_CL B (|b2⟩⟨0|)."""
    return self.A(ket_1q(b1) * ket0.H) * self.B(ket_1q(b2) * ket0.H)


# --- Test 1: N = 2 (entspricht TEIL 1: superdense_concrete_op & pair_decomp) ---
loc_2q = SuperdenseTensorLocaleN(0, 1, nqubits=2)
for b1 in (0, 1):
  for b2 in (0, 1):
    ket_b1b2 = sp.Matrix([1 if r == 2 * b1 + b2 else 0 for r in range(4)])
    M_proto_4x4 = sp.simplify(loc_2q.protocol_op(b1, b2))
    assert M_proto_4x4 == ket_b1b2 * ket00.H
    assert M_proto_4x4 == loc_2q.split_op(b1, b2)
    # Ergänzung  für superdense_concrete_ket:
    U_alice = (Z2 if b1 else I2) * (X2 if b2 else I2)
    bob_decode_4x4 = sp.kronecker_product(H2, I2) * CNOT4
    assert sp.simplify(bob_decode_4x4 * sp.kronecker_product(U_alice, I2) * beta00) == ket_b1b2

# --- Test 2: N = 3 (entspricht TEIL 3: sd_0_2 und sd_2_0 inkl. psi_global) ---
alpha, beta, gamma = sp.symbols("alpha beta gamma")
psi_global = sp.zeros(8, 1)
psi_global[0b000] = alpha  # |0,0,0⟩
psi_global[0b010] = beta   # |0,1,0⟩
psi_global[0b111] = gamma  # |1,1,1⟩

for ax_A, ax_B in [(0, 2), (2, 0)]:  # exakt sd_0_2 und sd_2_0 aus Isabelle
  loc = SuperdenseTensorLocaleN(ax_A, ax_B, nqubits=3)
  for b1 in (0, 1):
    for b2 in (0, 1):
      ket_b1b2 = sp.Matrix([1 if r == 2 * b1 + b2 else 0 for r in range(4)])
      M_proto_8x8 = sp.simplify(loc.protocol_op(b1, b2))
      M_ziel_8x8 = loc.AB(ket_b1b2 * ket00.H)
      M_split_8x8 = loc.split_op(b1, b2)
      M_proj_8x8 = loc.AB(ket_b1b2 * ket_b1b2.H)

      psi_final = sp.simplify(M_proto_8x8 * psi_global)

      # Erwarteter Endzustand laut sd_0_2_psi_global bzw. sd_2_0_psi_global
      q_links, q_rechts = (b1, b2) if (ax_A, ax_B) == (0, 2) else (b2, b1)
      psi_erwartet = sp.zeros(8, 1)
      psi_erwartet[(q_links << 2) | (0 << 1) | q_rechts] = alpha
      psi_erwartet[(q_links << 2) | (1 << 1) | q_rechts] = beta

      assert M_proto_8x8 == M_ziel_8x8   # superdense_coding_correct
      assert M_proto_8x8 == M_split_8x8  # superdense_coding_split
      assert sp.simplify(M_proj_8x8 * psi_final) == psi_final  # state_in_AB
      assert psi_final == psi_erwartet   # sd_0_2_psi_global / sd_2_0_psi_global

def format_ket(vec: sp.Matrix, nqubits: int) -> str:
  """Formatiert einen 2^N x 1 Spaltenvektor lesbar in Ket-Notation."""
  terms = []
  for idx in range(1 << nqubits):
    amp = sp.simplify(vec[idx, 0])
    if amp != 0:
      bits = ",".join(str((idx >> (nqubits - 1 - k)) & 1) for k in range(nqubits))
      terms.append(f"|{bits}⟩" if amp == 1 else f"({amp})*|{bits}⟩")
  return " + ".join(terms) if terms else "0"


# --- Test 3: N = 4 (16x16-Raum: Alice = Achse 3, Bob = Achse 1, Zuschauer = 0, 2) ---
loc_4q = SuperdenseTensorLocaleN(axis_A=3, axis_B=1, nqubits=4)

# Symbolischer 4-Qubit-Zustand: |0,0,1,0⟩ und |1,0,0,0⟩ überleben, |1,1,1,0⟩ fällt weg (Bob != 0)
psi_global_4q = sp.zeros(16, 1)
psi_global_4q[0b0010] = alpha  # |0,0,1,0⟩
psi_global_4q[0b1000] = beta   # |1,0,0,0⟩
psi_global_4q[0b1110] = gamma  # |1,1,1,0⟩

for b1 in (0, 1):
  for b2 in (0, 1):
    ket_b1b2 = sp.Matrix([1 if r == 2 * b1 + b2 else 0 for r in range(4)])
    M_proto_16x16 = sp.simplify(loc_4q.protocol_op(b1, b2))
    M_proj_16x16 = loc_4q.AB(ket_b1b2 * ket_b1b2.H)

    assert M_proto_16x16 == loc_4q.AB(ket_b1b2 * ket00.H)
    assert M_proto_16x16 == loc_4q.split_op(b1, b2)

    # 1) Exakter Gegenpart zu lemma sd_3_1_ket_q0_0_q2_0 für alle Zuschauer-Bits q0, q2
    for q0 in (0, 1):
      for q2 in (0, 1):
        ket_in = sp.zeros(16, 1)
        ket_in[(q0 << 3) | (0 << 2) | (q2 << 1) | 0] = 1
        ket_exp = sp.zeros(16, 1)
        ket_exp[(q0 << 3) | (b2 << 2) | (q2 << 1) | b1] = 1
        assert sp.simplify(M_proto_16x16 * ket_in) == ket_exp

    # 2) Symbolischer 4-Qubit-Endzustand + Projektions-Check (state_in_AB)
    psi_final_4q = sp.simplify(M_proto_16x16 * psi_global_4q)
    psi_exp_4q = sp.zeros(16, 1)
    psi_exp_4q[(0 << 3) | (b2 << 2) | (1 << 1) | b1] = alpha
    psi_exp_4q[(1 << 3) | (b2 << 2) | (0 << 1) | b1] = beta
    assert sp.simplify(M_proj_16x16 * psi_final_4q) == psi_final_4q
    assert psi_final_4q == psi_exp_4q

# Konkrete Beispiel-Ausgaben passend zu "value" in Isabelle für (b1, b2) = (1, 0)
M_10_4q = sp.simplify(loc_4q.protocol_op(1, 0))
ket_1010 = sp.zeros(16, 1)
ket_1010[0b1010] = 1

print("N=4 konkret (b1=1, b2=0 auf |1,0,1,0⟩):", format_ket(M_10_4q * ket_1010, 4))
print("N=4 global  (b1=1, b2=0 auf Ψ_4q):     ", format_ket(M_10_4q * psi_global_4q, 4))
print("Alle N=2 (4x4), N=3 (8x8) und N=4 (16x16) Checks erfolgreich bestanden!")

# --- Test 4: N = 5 (32x32-Raum mit 3 Zuschauer-Qubits auf Achsen 0, 2 und 3) ---
loc_5q = SuperdenseTensorLocaleN(axis_A=4, axis_B=1, nqubits=5)

for b1 in (0, 1):
  for b2 in (0, 1):
    ket_b1b2 = sp.Matrix([1 if r == 2 * b1 + b2 else 0 for r in range(4)])
    M_proto_32x32 = sp.simplify(loc_5q.protocol_op(b1, b2))

    # Operator-Checks analog zu superdense_coding_correct & superdense_coding_split
    assert M_proto_32x32 == loc_5q.AB(ket_b1b2 * ket00.H)
    assert M_proto_32x32 == loc_5q.split_op(b1, b2)

    # Zustands-Check für alle 8 Belegungen der 3 Zuschauer-Qubits (q0, q2, q3)
    for q0 in (0, 1):
      for q2 in (0, 1):
        for q3 in (0, 1):
          ket_in = sp.zeros(32, 1)
          ket_in[(q0 << 4) | (0 << 3) | (q2 << 2) | (q3 << 1) | 0] = 1
          ket_exp = sp.zeros(32, 1)
          ket_exp[(q0 << 4) | (b2 << 3) | (q2 << 2) | (q3 << 1) | b1] = 1
          assert sp.simplify(M_proto_32x32 * ket_in) == ket_exp
          M_proj_32x32 = loc_5q.AB(ket_b1b2 * ket_b1b2.H)
          assert sp.simplify(M_proj_32x32 * ket_exp) == ket_exp

# Konkretes Beispiel: (b1, b2) = (0, 1) auf |1,0,0,1,0⟩ liefert |1,1,0,1,0⟩
M_01_5q = sp.simplify(loc_5q.protocol_op(0, 1))
ket_start = sp.zeros(32, 1)
ket_start[0b10010] = 1
ket_ziel = M_01_5q * ket_start
ziel_idx = [i for i in range(32) if ket_ziel[i, 0] != 0][0]
print(f"N=5 Check OK! Aus |1,0,0,1,0⟩ wird |{','.join(f'{ziel_idx:05b}')}⟩")