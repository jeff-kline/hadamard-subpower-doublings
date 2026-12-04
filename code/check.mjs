// Dependency-free exact checks on the polynomial-matrix constructions.
import assert from 'node:assert/strict';
const range = n => Array.from({length:n}, (_, i) => i);
const matrix = (n,f) => range(n).map(i => range(n).map(j => f(i,j)));
const degree = u => u[0][0].length;
function walsh(i,j) {
    let bits=i & j, sign=1;
    while (bits) { sign=-sign; bits &= bits-1; }
    return sign;
}
const seed = d => matrix(d,(i,j)=>[walsh(i,j)]);
function doubleLength(u) {
    const d=u.length, h=d/2;
    return matrix(d,(i,j)=>[...u[i][j%h], ...u[i][j%h+h].map(x=>j<h?x:-x)]);
}
function product(u,v) {
    const d=u.length, a=degree(u), b=degree(v);
    return matrix(d,(i,j)=>range(d*a*b).map(t=>{
        const s=Math.floor(t/b);
        return u[i][s%d][Math.floor(s/d)]*v[s%d][j][t%b];
    }));
}
function sum(u,v) {
    const d=u.length, dd=d*d;
    return matrix(2*dd,(row,col)=>{
        const x=Math.floor((row%dd)/d), y=row%d, c=x^y;
        const p=Math.floor(col%dd/d), q=col%d;
        const second=col>=dd?-1:1;
        if (row<dd) {
            return [...u[c^q][p].map(s=>walsh(x,c^q)*s),
                ...v[c^p][q].map(s=>second*walsh(x,p)*s)];
        }
        return [...v[q][c^p].slice().reverse().map(s=>-walsh(x,p)*s),
            ...u[p][c^q].slice().reverse().map(s=>second*walsh(x,c^q)*s)];
    });
}
function verify(u) {
    const d=u.length, n=degree(u);
    for (const row of u) for (const p of row) {
        assert.equal(p.length,n);
        assert.ok(p.every(v=>v===1 || v===-1));
    }
    for (let i=0;i<d;i++) for (let j=0;j<d;j++) for(let h=0;h<n;h++){
        let s=0;
        for (let a=0;a<d;a++) for(let t=h;t<n;t++) s+=u[i][a][t]*u[j][a][t-h];
        assert.equal(s,i===j && h===0?d*n:0);
    }
    console.log('PASS full integer polynomial Gram, width',d,'length',n);
}
const one=seed(2), two=doubleLength(one), three=sum(one,two);
// Phoong and Lin (2003), Section 4, displayed E_1, at lengths 1 and 2.
const printed=matrix(4,(i,j)=>{
    const sameBlock=(i<2)===(j<2);
    return [...one[i%2][j%2].map(s=>sameBlock?s:-s), ...two[i%2][j%2]];
});
const cross=printed.reduce((total,row)=>
    total+row[0].reduce((s,x,t)=>s+x*row[2][t],0),0);
assert.equal(cross,4);
console.log('PASS 2003 formula comparison, off-diagonal Gram entry',cross);
// The same output parameters are attainable by a different matrix.
const widthFourLengthThree = [
    ['+-+', '-++', '-++', '+++'],
    ['---', '+--', '-++', '+-+'],
    ['++-', '-+-', '+++', '--+'],
    ['--+', '+++', '+-+', '--+'],
].map(row => row.map(word => Array.from(word, sign => sign === '+' ? 1 : -1)));
verify(widthFourLengthThree);
verify(three);
const four=doubleLength(two), five=sum(one,four);
verify(five);
const fifteen=sum(three,doubleLength(doubleLength(three)));
verify(fifteen);
const composed=product(three,five);
verify(composed);
const direct=matrix(3*three.length,(i,j)=>three[Math.floor(i/3)][Math.floor(j/3)][(j%3-i%3+3)%3]);
for(let i=0;i<direct.length;i++) for(let j=0;j<=i;j++)
    assert.equal(direct[i].reduce((a,x,t)=>a+x*direct[j][t],0),i===j?direct.length:0);
console.log('PASS full real Hadamard Gram, order',direct.length);
three[2][1][0]*=-1;
assert.throws(()=>verify(three),assert.AssertionError);
console.log('PASS one-sign negative control');
