# Winning strategies in the even and balance games

These Lean 4 proofs show that in both the even game and the balance game, Player 2 has **a computable winning strategy** for all sufficiently large $`k`$.

A paper presenting these results and their proofs is in preparation.

## The even game

In each round, Player 1 offers a set $`R`$ of $`k`$ distinct positive integers. None of these integers may have appeared in any previous offer by Player 1. Player 2 must choose an even integer in $`[\min R,\max R]`$ that Player 2 has never chosen before. Either player may use a number previously chosen by the other. Player 2 wins by continuing to reply forever.

In [Theorem 5.3][three], Barmpalias, Zhang and Zhan (BZZ) prove that Player 1 wins for $`k=3`$. [BZZ leave the winner open][problems] for $`k>3`$.

**[Theorem E (uniform form)](Balance_Game/EvenUniform.lean#L28).** Player 2 has a computable winning strategy for every

$$
k\ge 25\cdot 2^{100}(5^6+1)+1.
$$

[A single Turing machine](Balance_Game/EvenUniform.lean#L20) implements this strategy for all such $`k`$. It computes Player 2’s reply from Player 1’s earlier offers and the current offer. It does not need $`k`$ as a separate input.

In particular, [Player 2 wins](Balance_Game/EvenUniform.lean#L34) for $`k=2^{119}`$. The proof does not decide $`k=4`$.

## The balance game

Fix an integer $`k\ge 1`$. The players choose numbers from $`\{0,1,2,\ldots\}`$. Initially $`A=D=\varnothing`$. In each round:

1. Player 1 chooses a number not in $`A`$ and adds it to $`A`$.
2. Player 2 passes or chooses an even number not in $`D`$ and adds it to $`D`$.

The sets $`A`$ and $`D`$ may overlap. If both players choose the same number, their choices count as two separate moves.

**Winning rule.** For each $`n\ge 0`$, keep an initially empty list. Whenever a player chooses a number at most $`n`$, append that player’s name to the list for $`n`$. Passes and choices greater than $`n`$ leave that list unchanged.

Player 1 wins as soon as either player’s name appears $`k+1`$ times in a row on any list. Player 2 wins if this never happens.

> **Remark on the corrected balance game.** We take this to be the intended rule in [BZZ, §5.1][games]. For example, if both players choose $`4`$, both names appear on the list for $`n=4`$, even though the second choice leaves $`A\cup D`$ unchanged.

**[Theorem D (uniform form)](Balance_Game/Uniform.lean#L33).** Player 2 has a computable winning strategy for every

$$
k\ge J=2^{305}+2^{152}+1.
$$

A single Turing machine implements this balance-game strategy for all such $`k`$. It computes Player 2’s reply from the previous moves and Player 1’s current choice. It does not need $`k`$ as a separate input.

The [stronger bounds](Balance_Game/Results.lean#L60) hold for every $`n`$: Player 1’s name appears at most $`J`$ times in a row on the list for $`n`$, and Player 2’s name never appears twice in a row.

## Consequences of the balance-game strategy

For $`X\subseteq\mathbb N`$, let $`X_n`$ denote the first $`n`$ bits of the characteristic sequence of $`X`$. Write $`C`$ for plain Kolmogorov complexity and $`K`$ for prefix-free Kolmogorov complexity.

We use the three preorders in [BZZ, Table 1][orders], following [Downey, Hirschfeldt and LaForte (2004)][dhl]. In each definition, the constant in $`O(1)`$ is independent of $`n`$.

- **Relative Kolmogorov:** $`X\le_{rK}Y`$ if and only if $`C(X_n\mid Y_n)=O(1)`$.
- **Plain Kolmogorov:** $`X\le_C Y`$ if and only if $`C(X_n)\le C(Y_n)+O(1)`$.
- **Prefix-free Kolmogorov:** $`X\le_K Y`$ if and only if $`K(X_n)\le K(Y_n)+O(1)`$.

For each preorder, two sets have the same degree if each is below the other.

- **[Gainless strong compression](Balance_Game/Final.lean#L74).** For every computably enumerable (c.e.) set $`X`$ there is a single c.e. set $`Y`$ such that, for $`m=\lfloor n/2\rfloor`$, both $`C(X_n\mid Y_m)`$ and $`C(Y_m\mid X_n)`$ are bounded independently of $`n`$. Thus every c.e. set is well-compressible, answering [BZZ, §6, problem (i)][problems] affirmatively.
- **[Least upper bounds](Balance_Game/Final.lean#L80).** Every pair of c.e. sets has a common c.e. join for all three preorders, even when competing upper bounds need not be c.e.
- **[Density](Balance_Game/Final.lean#L84).** For each preorder, any two strictly comparable c.e. degrees have a c.e. degree strictly between them. This answers [BZZ, §6, problem (ii)][problems] affirmatively.

The last two results settle all six entries marked “?” for c.e. sets in [BZZ, Table 3][table3].

## Build and verify

With [Lean 4.24.0](lean-toolchain) and Lake, run the following from the repository root:

```sh
sh verify.sh
```

The [script](verify.sh) builds the library, [checks the axiom dependencies](Checks.lean) and [replays the proofs](Recheck.lean) with Lean’s kernel. See the [verification record](VERIFICATION.md). To use the library, write `import Balance_Game`.

## References

- **BZZ.** George Barmpalias, Xiaoyan Zhang and Bohua Zhan. *Compression of enumerations and gain*. Annals of Pure and Applied Logic **177**(10), 103792, 2026. [DOI](https://doi.org/10.1016/j.apal.2026.103792) · [arXiv:2304.03030v2](https://arxiv.org/abs/2304.03030v2). Section, theorem and page numbers above refer to the second arXiv version.

- **DHL.** Rod G. Downey, Denis R. Hirschfeldt and Geoff LaForte. *Randomness and reducibility*. Journal of Computer and System Sciences **68**(1), 96–114, 2004. [DOI][dhl].

[dhl]: https://doi.org/10.1016/j.jcss.2003.07.004
[orders]: https://arxiv.org/pdf/2304.03030v2#page=3
[table3]: https://arxiv.org/pdf/2304.03030v2#page=6
[games]: https://arxiv.org/pdf/2304.03030v2#page=16
[three]: https://arxiv.org/pdf/2304.03030v2#page=19
[problems]: https://arxiv.org/pdf/2304.03030v2#page=20
