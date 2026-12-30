// Multipart benchmark: Go's mime/multipart (see README.md).
package main

import (
	"bytes"
	"fmt"
	"io"
	"mime/multipart"
	"os"
	"time"
)

const B = "bend-kit-0123456789abcdef0123456789abcdef"

func blob() []byte {
	b, x := make([]byte, 1<<20), uint32(1)
	for i := range b {
		x = x*1103515245 + 12345
		b[i] = byte(x >> 24)
	}
	return b
}

func chk(h uint32, b []byte) uint32 {
	for _, c := range b {
		h = h*31 + uint32(c)
	}
	return h
}

func ms(t0 time.Time) float64 { return float64(time.Since(t0).Nanoseconds()) / 1e6 }

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func decode(raw []byte) (names, bodies [][]byte) {
	r := multipart.NewReader(bytes.NewReader(raw), B)
	for {
		p, err := r.NextPart()
		if err == io.EOF {
			return
		}
		must(err)
		b, err := io.ReadAll(p)
		must(err)
		names, bodies = append(names, []byte(p.FormName())), append(bodies, b)
	}
}

func sum(names, bodies [][]byte) uint32 {
	h, n := uint32(0), 0
	for i := range names {
		h = chk(chk(h, names[i]), bodies[i])
		n += len(names[i]) + len(bodies[i])
	}
	return h + uint32(n)
}

func main() {
	if os.Args[1] == "small" {
		smallForm()
		return
	}
	data := blob()

	t0 := time.Now()
	var buf bytes.Buffer
	w := multipart.NewWriter(&buf)
	must(w.SetBoundary(B))
	f, err := w.CreateFormField("title")
	must(err)
	f.Write([]byte("hello multipart"))
	f, err = w.CreateFormFile("blob", "blob.bin")
	must(err)
	f.Write(data)
	f, err = w.CreateFormField("note")
	must(err)
	f.Write([]byte("end"))
	must(w.Close())
	t := ms(t0)
	out := buf.Bytes()
	if os.Args[1] == "encode" {
		fmt.Printf("encode\t%.3f\t%d\n", t, chk(0, out)+uint32(len(out)))
		return
	}

	t0 = time.Now()
	names, bodies := decode(out)
	t = ms(t0)
	fmt.Printf("decode\t%.3f\t%d\n", t, sum(names, bodies))
}

func smallForm() {
	var small bytes.Buffer
	w := multipart.NewWriter(&small)
	must(w.SetBoundary(B))
	for i := range 8 {
		must(w.WriteField(fmt.Sprintf("field%d", i), fmt.Sprintf("value %d", i)))
	}
	must(w.Close())
	t0 := time.Now()
	acc := uint32(0)
	for range 1000 {
		acc += sum(decode(small.Bytes()))
	}
	fmt.Printf("small\t%.3f\t%d\n", ms(t0), acc)
}
