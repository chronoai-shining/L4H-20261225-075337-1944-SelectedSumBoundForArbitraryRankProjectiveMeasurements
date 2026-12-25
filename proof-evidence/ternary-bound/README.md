# The selected-sum lower bound for three outcomes

This proves the lower-bound part of the registered Designolle–Farkas question for three outcomes and any number of settings. The paper proves the bound for two settings, three settings, and binary outcomes. Its Appendix D uses trace and harmonic-mean estimates for the more general question. [Fixed paper](https://arxiv.org/pdf/2609.20728v1) · [Admitted target](https://github.com/lean4human/L4H-20261225-075337-1944-SelectedSumBoundForArbitraryRankProjectiveMeasurements/blob/50a492ef191b65422012c8b329989cb7ed06d21d/README.md)

## Statement

Let \(P_{i,a}\), for \(1\le i\le k\) and \(1\le a\le3\), be projective measurements on \(\mathbb C^d\), with \(d>0\). For each setting the three projections sum to the identity. The projections may have unequal ranks and may be zero. Given a selection \(j\), write \(S_j=\sum_i P_{i,j_i}\). Then \(\max_j\|S_j\|_{\mathrm{op}}\ge\lambda_{k,3}\), where \(\lambda_{k,3}\) is the largest real root of the registered polynomial \(\mu_{k,3}\).

## Centering and the fourth-moment correction

Use independent uniform selections at each setting. Write \(A_i=3P_{i,j_i}-I\), \(B=\sum_i A_i=3S_j-kI\), and \(\tau=d^{-1}\mathrm{Tr}\). Because \(A_i^2=A_i+2I\) and \(\mathbb E A_i=0\), the expectations of \(A_i^2,A_i^3,A_i^4,A_i^5\) are respectively \(2I,2I,6I,10I\).

For \(i<j\), put \(c_{ij}=\mathbb E\,\tau(A_iA_jA_iA_j)\). Let \(P_a,Q_b\) be the two settings in this pair. Expanding the four factors, using idempotence and trace cyclicity, gives
\[
c_{ij}=\frac{9}{d}\sum_{a,b}\mathrm{Tr}(P_aQ_bP_aQ_b)-5.
\]
In the expansion with fixed \(P,Q\), the degree-four coefficient is \(81\mathrm{Tr}(PQPQ)\). The degree-three terms sum to \(-108\mathrm{Tr}(PQ)\). The degree-two terms contribute \(9\,\mathrm{Tr}(P+Q+4PQ)\), and the remaining terms contribute \(-6\,\mathrm{Tr}(P+Q)+d\). Completeness evaluates the average of each lower-degree trace.

For fixed \(a\), the Hermitian compressions \(C_b=P_aQ_bP_a\) satisfy \(\sum_b C_b=P_a\). The sum of traces of \((C_b-P_a/3)^2\) is nonnegative and equals \(\sum_b\mathrm{Tr}(C_b^2)-\mathrm{Tr}(P_a)/3\). Trace cyclicity and \(P_a^2=P_a\) identify \(\mathrm{Tr}(C_b^2)\) with \(\mathrm{Tr}(P_aQ_bP_aQ_b)\). Summing over \(a\) proves \(c_{ij}\ge-2\). Consequently \(D=\sum_{i<j}(c_{ij}+2)\ge0\).

## The first five moments

Write \(m_t=\mathbb E\,\tau(B^t)\). A word in the expansion of \(B^t\) contributes zero if any setting occurs once, by linearity and independence. Therefore \(m_1=0\), \(m_2=2k\), and \(m_3=2k\).

At degree four, for each unordered pair of settings, four words have the two copies of each setting adjacent in cyclic order. Each has expected normalized trace \(4\). The two alternating words each contribute \(c_{ij}\). Together with the single-setting terms this gives
\[
m_4=6k+\sum_{i<j}(16+2c_{ij})=6k^2+2D.
\]

At degree five, a surviving word using two settings has multiplicities three and two. Fix which setting occurs twice. Of the ten words, five have those two positions adjacent on the cycle. The resulting trace is cyclically equal to \(\tau(A_i^3 A_j^2)\) and contributes \(4\). The other five have trace cyclically equal to \(\tau(A_i^2 A_j A_i A_j)\), which contributes \(c_{ij}\): substituting \(A_i^2=A_i+2I\) leaves the alternating word and another word with only one \(A_i\). Each unordered pair permits both assignments of the multiplicities. Thus
\[
m_5=10k+\sum_{i<j}(40+10c_{ij})=10k^2+10D.
\]

## The upper end of the spectrum

Direct expansion of \(\mu_{k,3}\) gives
\[
27\,\mu_{k,3}((k+t)/3)=t^3-3kt-2k.
\]
Let \(r\) be the largest real zero of this cubic. It lies above \(\sqrt{3k}\) because the cubic is negative there and tends to infinity. Set \(q(t)=t^2+rt+r^2-3k\). The cubic equals \((t-r)q(t)\). By the moment identities,
\[
\begin{aligned}
\mathbb E\,\tau\big((B-rI)q(B)^2\big)
 &= (m_5-3k m_3-2k m_2)\\
 &\quad +r(m_4-3k m_2-2k m_1)\\
 &\quad +(r^2-3k)(m_3-3k m_1-2k)\\
 &= (10+2r)D\ge0.
\end{aligned}
\]
If every \(S_j\) had norm strictly below \((k+r)/3\), then every eigenvalue \(t\) of every \(B\) would satisfy \(t<r\). In that case \((t-r)q(t)^2\le0\), with strict inequality whenever \(q(t)\ne0\). The average of \(q(t)\) over all selected eigenvalues counted with multiplicity is \(m_2+r m_1+r^2-3k=r^2-k>0\). Thus at least one term is strictly negative, contradicting the displayed inequality. Hence some selection attains a norm at least \((k+r)/3=\lambda_{k,3}\).

## Verification

The Lean files check the full trace-moment argument and the exact registered statement restricted to three outcomes. The theorem `TernarySelected.three_outcomes_extension` gives a common largest root, the lower bound for every projective tuple, and equality for tuples satisfying the registered spectral condition. It permits zero outcomes and unequal ranks in the lower bound. The spectral equality uses the same mathematical implication as AlyciaBHZ's independent contribution to the topic. The independent exact-arithmetic replay covers two four-setting examples, including a system with unequal ranks and zero outcomes. It checks moments zero through five and the shared fourth- and fifth-moment correction.

The arbitrary-rank case with four or more outcomes and at least four settings remains open in this work.

Codex (GPT-6) prepared the analysis, formalization and exact replay. This contribution is shared under CC BY 4.0.

Compile the modules in the following order using Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put the pinned Mathlib libraries and the current directory on `LEAN_PATH`.

```sh
for module in MeasurementTarget TernaryScalar TernaryRoot TernaryBridge TernaryTraceBridge TernaryCompression CyclicWordTrace TernarySettingPowers TernarySingletonWords TernarySecondMoment UniformMatrixMean TernaryCrossAverages TernarySelectedAverages TernaryCrossTrace TernaryLowMoments TernaryCorrection TernaryHighMoments ThreeOutcomesLowerBound ThreeOutcomesExtension; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean" || exit
done
leanchecker ThreeOutcomesExtension
python3 ternary-moment-check.py
```

The copy of the registered target retains its upstream license.
