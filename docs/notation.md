# Notation

This page collects the definitions that the paper makes outside its numbered statements. The statements on [What is proved](what-is-proved.md) and on the [verification page](verification.md) use them. Equation numbers are those of the paper.

## Model

$`n`$ is the number of rows of $`\mathbf Z`$ and $`p`$ the number of columns, and $`y:=p/n`$. The random matrix is

```math
\mathbf H=\mathbf Z^{\mathsf T}A\mathbf Z+B,
```

with $`\mathbf Z\in\mathbb R^{n\times p}`$ random and $`A\in\mathbb R^{n\times n}`$, $`B\in\mathbb R^{p\times p}`$ deterministic and symmetric. $`\|\cdot\|`$ is the Euclidean norm of a vector and the operator norm of a matrix. For a square complex matrix, $`\Im K:=(K-K^*)/(2\mathrm i)`$. For nonnegative $`a,b`$, $`a\asymp b`$ means $`C^{-1}b\leq a\leq Cb`$ for a constant $`C\geq1`$ independent of $`n`$. Unless stated otherwise, $`c,C>0`$ are constants independent of $`n`$ that may change from line to line. In Section 2 and Appendix A they may depend on $`\tau`$, $`\tau_0`$ and the other fixed parameters of the statement. The constant $`\tau_0\in(0,1)`$ is fixed.

- **(C1)** The entries $`\mathbf z_{ij}`$ are i.i.d. (their law may depend on $`n`$), with $`\mathbb E\mathbf z_{ij}=0`$, $`\mathbb E|\mathbf z_{ij}|^2=1/n`$ and $`\mathbb E|\sqrt n\,\mathbf z_{ij}|^4\leq\mathcal K_4`$ for a constant $`\mathcal K_4>0`$ independent of $`n`$.
- **(C2)** $`\tau_0\leq\|A\|\leq\tau_0^{-1}`$ and $`\|B\|\leq\tau_0^{-1}`$.
- **(C3)** $`\tau_0\leq y\leq\tau_0^{-1}`$.
- **(C4)** $`\mathbf Z`$ has support $`\chi`$ for some $`\chi`$ as in Definition 1.3: $`n^{-1/2}\leq\chi\leq n^{-c_\chi}`$ and $`\max_{i,j}|\mathbf z_{ij}|\prec\chi`$.

The relation $`\prec`$ and the notation $`O_\prec`$ are in Definition 1.1, "high probability" in Definition 1.2.

## Resolvents and the deterministic law

$`\mathbb C^+:=\{z=E+\mathrm i\eta:E\in\mathbb R,\ \eta>0\}`$, so $`E=\Re z`$ and $`\eta=\Im z`$. For $`z\in\mathbb C^+`$, $`\mathbf G(z):=(\mathbf H-zI_p)^{-1}`$ and $`m_n(z):=n^{-1}\operatorname{Tr}\mathbf G(z)`$. The linearized resolvent $`\mathbf J(z)`$ is in Definition 1.5 and its deterministic equivalent $`\Pi(z)`$ in Definition 1.10. The deterministic equivalent $`M(z)`$ of $`\mathbf G(z)`$ solves

```math
M(z)=\bigl(B+q(z)I_p-zI_p\bigr)^{-1},\quad\Im M(z)>0,\qquad q(z)=\frac1n\operatorname{Tr}\Bigl[A\Bigl(I_n+\bigl[\tfrac1n\operatorname{Tr}M(z)\bigr]A\Bigr)^{-1}\Bigr],\tag{1.4}
```

where $`\Im M(z)>0`$ means positive definite. With $`m(z):=n^{-1}\operatorname{Tr}M(z)`$ this reduces to the scalar system

```math
m(z)=\frac1n\operatorname{Tr}\bigl(B+(q(z)-z)I_p\bigr)^{-1},\quad\Im m(z)>0,\qquad q(z)=\frac1n\operatorname{Tr}\bigl[A(I_n+m(z)A)^{-1}\bigr].\tag{1.5}
```

$`F`$ is the probability measure on $`\mathbb R`$ with $`m(z)=y\int(x-z)^{-1}F(\mathrm dx)`$. Further, $`h(z):=z-q(z)`$, $`\varphi(u):=n^{-1}\operatorname{Tr}[A(I_n+uA)^{-1}]`$ and $`R(z):=(I_n+m(z)A)^{-1}`$. Thus $`q=\varphi(m)`$ and $`M=(B-hI_p)^{-1}`$.

For real $`h`$ outside the spectrum of $`B`$, $`\widetilde m(h):=n^{-1}\operatorname{Tr}(B-hI_p)^{-1}`$. The admissible domain and the map $`x`$ are

```math
\mathcal D:=\{h\in\mathbb R\setminus\operatorname{spec}(B):\det(I_n+\widetilde m(h)A)\neq0\},\qquad x(h):=h+\frac1n\operatorname{Tr}\bigl[A(I_n+\widetilde m(h)A)^{-1}\bigr].
```

$`\mathcal D_+`$ is the part of $`\mathcal D`$ where $`x'>0`$ (Lemma 1.7). The atoms $`\mathcal A`$ of $`F`$, the intervals $`[l_k,u_k]`$ of its support and the set $`\mathcal E`$ of their endpoints ("edges") are in Corollary 1.8. For an edge $`e`$, let $`J_e`$ be the component of $`\mathcal D_+`$ that $`x`$ maps onto the gap next to $`e`$. The parameter $`h_e`$ is the endpoint of $`J_e`$ at which $`x(h)\to e`$. Regular edges and regular bulk components are in Definition 1.9.

## Spectral domains and error parameters

$`\tau\in(0,1)`$ is fixed and sufficiently small, $`\tau'>0`$ is independent of $`n`$, and $`\tau_{\mathcal A}>0`$ is a fixed small constant depending only on $`\tau`$ and $`\tau_0`$. With $`\operatorname{dist}(E,\varnothing)=+\infty`$,

```math
\Theta^{\mathrm{all}}(\tau,n):=\bigl\{E+\mathrm i\eta:|E|\leq\tau^{-1},\ n^{-1+\tau}\leq\eta\leq\tau^{-1},\ \operatorname{dist}(E,\mathcal A)\geq\tau_{\mathcal A}\bigr\},\tag{1.8}
```

```math
\Theta^{\mathrm{out}}(\tau,\tau',n):=\{z\in\Theta^{\mathrm{all}}(\tau,n):\operatorname{dist}(E,\operatorname{supp}F)\geq\tau'\},\tag{1.9}
```

```math
\Theta^{\mathrm{edge}}_e(\tau,\tau',n):=\{z\in\Theta^{\mathrm{all}}(\tau,n):|E-e|\leq\tau'\},\tag{1.10}
```

```math
\Theta^{\mathrm{bulk}}_k(\tau,\tau',n):=\{z\in\Theta^{\mathrm{all}}(\tau,n):l_k+\tau'\leq E\leq u_k-\tau'\}.\tag{1.11}
```

The domains $`\widetilde\Theta^{\mathrm{edge}}_e(\tau,\tau')`$, $`\widetilde\Theta^{\mathrm{bulk}}_k(\tau,\tau')`$ and $`\widetilde\Theta^{\mathrm{out}}(\tau,\tau')`$ drop the conditions $`\eta\geq n^{-1+\tau}`$ and $`\operatorname{dist}(E,\mathcal A)\geq\tau_{\mathcal A}`$ and keep $`\eta>0`$. For $`0<\varepsilon\leq\tau`$, the common, edge and outside domains with an extra argument $`\varepsilon`$, such as $`\Theta^{\mathrm{all}}(\tau,n;\varepsilon)`$, replace $`\eta\geq n^{-1+\tau}`$ by $`\eta\geq n^{-1+\varepsilon}`$. The control parameter is

```math
\Psi(z):=\sqrt{\frac{\Im m(z)}{n\eta}}+\frac1{n\eta}.\tag{1.12}
```

$`\tau_{\mathrm{edge}}`$ is the constant of Lemma 2.3 and $`\tau'_0:=\tau_{\mathrm{edge}}/2`$. The paper takes $`\tau_{\mathcal A}\leq\tau_*/2`$, with $`\tau_*`$ from Lemma B.1.

## Eigenvalues, ridge regularization

$`\lambda_1\geq\dots\geq\lambda_p`$ are the eigenvalues of $`\mathbf H`$, $`\mu_{\mathbf H}:=p^{-1}\sum_j\delta_{\lambda_j}`$, and the classical locations are $`\gamma_j:=\sup\{x\in\mathbb R:pF([x,\infty))\geq j-\tfrac12\}`$ for $`1\leq j\leq p`$. $`k_B(E):=\dim\ker(B-EI_p)`$.

For deterministic symmetric positive definite $`\Sigma,V\in\mathbb R^{p\times p}`$, $`\mathbf Q_V:=(\Sigma^{1/2}\mathbf Z^{\mathsf T}A\mathbf Z\Sigma^{1/2}+V)^{-1}`$ whenever this inverse exists, $`B_V:=\Sigma^{-1/2}V\Sigma^{-1/2}`$ and $`\mathbf H_V:=\mathbf Z^{\mathsf T}A\mathbf Z+B_V`$. The objects $`F_V,m_V,q_V,M_V`$ are $`F,m,q,M`$ with $`B=B_V`$. With $`A_-`$ the negative part of $`A`$ and $`\lambda_{\min}`$ the smallest eigenvalue, the positivity condition is

```math
\lambda_{\min}(V)\|\Sigma\|^{-1}-\|A_-\|(1+\sqrt y)^2\geq2\tau.\tag{1.16}
```

## Stability (Sections 2 and 4, appendices)

For an edge $`e`$, $`\kappa:=|E-e|`$ in Section 2. A point $`E`$ is on the support side of a left endpoint $`e`$ if $`E\geq e`$, and of a right endpoint if $`E\leq e`$. The residual is

```math
\Delta(u,z):=u-\frac1n\operatorname{Tr}\bigl(B+(\varphi(u)-z)I_p\bigr)^{-1},\tag{2.1}
```

and $`\Delta(u,z):=+\infty`$ if $`I_n+uA`$ or $`B+(\varphi(u)-z)I_p`$ is not invertible. In Lemma 4.1, $`\tau':=\min\{\tau_{\mathcal A},\tau'_0\}`$, $`\kappa:=\operatorname{dist}(E,\operatorname{supp}F)`$ and $`\hat\kappa:=\min\{\kappa,\tau'\}`$. In the appendices, $`r:=\operatorname{rank}(A)`$.

## Proofs of the local laws (Section 3)

**Truncation.** For $`\varepsilon\in(0,c_\chi/2)`$, $`\chi_\varepsilon:=n^\varepsilon\chi`$. $`\widetilde{\mathbf Z}`$ is $`\mathbf Z`$ with entries cut off at $`\chi_\varepsilon`$, then centred and scaled to variance $`1/n`$. $`\widetilde{\mathbf J}`$ and $`\widetilde m_n`$ are $`\mathbf J`$ and $`m_n`$ for $`\widetilde{\mathbf Z}`$.

**Indices.** The rows and columns of $`\mathbf J`$ are labelled by $`\mathcal I=\mathcal I_1\cup\mathcal I_2\cup\mathcal I_3`$, with $`\mathcal I_1=\{1,\dots,p\}`$, $`\mathcal I_2=\{p+1,\dots,p+n\}`$ and $`\mathcal I_3=\{p+n+1,\dots,p+2n\}`$. Letters $`i`$ run over $`\mathcal I_1`$ and $`\mu`$ over $`\mathcal I_2`$, and $`\mathbf z_{\mu i}`$ is the entry of $`\mathbf Z`$ in row $`\mu-p`$ and column $`i`$. For $`s,t\in\{1,2,3\}`$, $`P_s`$ is the projection onto $`\mathcal I_s`$ and $`K_{[st]}`$ is the block of $`K`$ on $`\mathcal I_s\times\mathcal I_t`$, $`K_{\mathbf u\mathbf v}:=\mathbf u^{\mathsf T}K\mathbf v`$, and an index $`a`$ in place of a vector stands for the basis vector $`e_a`$. $`\partial_{\mu i}`$ is the derivative in $`\mathbf z_{\mu i}`$, and $`\mathsf D_{\mu i}:=e_\mu e_i^{\mathsf T}+e_ie_\mu^{\mathsf T}`$.

**Domain and errors.** $`\mathcal S`$ is one of $`\Theta^{\mathrm{edge}}_e`$, $`\Theta^{\mathrm{bulk}}_k`$, $`\Theta^{\mathrm{out}}`$, under the regularity assumption of that part of Proposition 2.6, and $`g`$ is the function there. In Lemma 3.33 it may also be the common domain, when all edges and all bulk components are regular. For deterministic $`\phi\geq0`$,

```math
\varrho_\phi:=\sqrt{\frac{\Im m+\phi}{n\eta}},\qquad\Phi_\phi:=(1+\phi)^3(\varpi+\varrho_\phi).\tag{3.4}
```

Lemmas 3.24 to 3.29 are stated under the assumptions of Proposition 3.16, and there $`\varrho=\varrho_\phi`$ and $`\Phi=\Phi_\phi`$. With $`\kappa_E:=\operatorname{dist}(E,\mathcal E)`$, $`\Psi_{\mathrm{av}}:=\varpi^2/(\sqrt{\kappa_E+\eta}+\varpi)+1/(n\eta)`$. $`\kappa_k(\xi)`$ is the $`k`$-th cumulant of $`\xi`$, and $`\|Y\|_{2d}:=(\mathbb E|Y|^{2d})^{1/(2d)}`$.

**Self-energy.** With $`\mathbf X`$ and $`L_0`$ from Definition 1.5, $`\Gamma[K]:=\mathbb E[\mathbf XK\mathbf X]=\Gamma_{\mathrm d}[K]+\Gamma_{\mathrm o}[K]`$ for deterministic $`K`$, where

```math
\Gamma_{\mathrm d}[K]=\operatorname{diag}\bigl(\tfrac1n\operatorname{Tr}K_{[22]}I_p,\ \tfrac1n\operatorname{Tr}K_{[11]}I_n,\ 0\bigr)
```

and $`\Gamma_{\mathrm o}[K]`$ has the blocks $`\tfrac1nK_{[21]}^{\mathsf T}`$ and $`\tfrac1nK_{[12]}^{\mathsf T}`$ in positions $`[12]`$ and $`[21]`$ and zeros elsewhere. For random $`K`$, such as $`\mathbf J`$, $`\Gamma[K]`$ is given by these block formulas. Then $`q_n:=-n^{-1}\operatorname{Tr}\mathbf J_{[22]}`$ and

```math
\boldsymbol\Upsilon:=\mathbf X\mathbf J+\Gamma_{\mathrm d}[\mathbf J]\mathbf J,\qquad\boldsymbol\Upsilon^\circ:=\mathbf X\mathbf J+\Gamma[\mathbf J]\mathbf J.
```

$`\widetilde M:=(B-(z-q_n)I_p)^{-1}`$, $`\widetilde R:=(I_n+m_nA)^{-1}`$, $`\widehat M:=(B-(z-\varphi(m_n))I_p)^{-1}`$, and $`\widetilde\Pi`$ is $`\Pi`$ with $`(M,R,m)`$ replaced by $`(\widetilde M,\widetilde R,m_n)`$.

**Moment expansion (Lemma 3.28).** For deterministic real unit vectors $`\mathbf u,\mathbf v`$ and $`d\in\mathbb N`$, $`\mathcal M:=\|\boldsymbol\Upsilon^\circ_{\mathbf u\mathbf v}\|_{2d}`$, $`\mathbf w_{\mu i}:=(\mathsf D_{\mu i}\mathbf J)_{\mathbf u\mathbf v}`$ and

```math
\mathcal X_k:=\sum_{\mu,i}\frac{\kappa_{k+1}(\mathbf z_{\mu i})}{k!}\,\mathbb E\Bigl[\partial_{\mu i}^{\,k}\Bigl(\mathbf w_{\mu i}(\boldsymbol\Upsilon^\circ_{\mathbf u\mathbf v})^{d-1}(\overline{\boldsymbol\Upsilon^\circ_{\mathbf u\mathbf v}})^d\Bigr)\Bigr].
```

$`\mathcal R^{\mu i}_{\ell+1}`$ is the remainder of the cumulant expansion of order $`\ell`$ (Lemma 3.7) applied to $`\mathbf z_{\mu i}`$.

**Averaged bound (Lemma 3.29).** For deterministic $`F`$ with $`\|F\|\leq1`$, $`\mathbf Q:=n^{-1}\mathbf J(F\mathbf X+F\Gamma[\mathbf J]+\Gamma[\mathbf JF])\mathbf J`$. In Proposition 3.16 and in Lemmas 3.24 and 3.29, $`F`$ is a deterministic matrix, not the law.

**Comparison (Lemmas 3.30 and 3.31).** $`\check{\mathbf J}^{(\mathrm m)}`$ and $`\check m^{(\mathrm m)}_n`$ are $`\mathbf J`$ and $`m_n`$ for the matrix $`\check{\mathbf Z}^{(\mathrm m)}`$ of Lemma 3.30.
